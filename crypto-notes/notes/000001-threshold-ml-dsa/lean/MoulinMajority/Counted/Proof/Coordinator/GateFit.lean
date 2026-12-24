import MoulinMajority.Counted.Proof.Coordinator.FormDefs
import MoulinMajority.Counted.Proof.Coordinator.JudgeNote
import MoulinMajority.Counted.Proof.Programs.ByteLeanCut
import MoulinMajority.Counted.Proof.Programs.LatePure
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' : Code} {a b m m' n β π : ℕ} {j : Party G} {f : Form} {S : List (Party G)}

def heardAt (f : Form) (S : List (Party G)) (A : List Bytes) (j : Party G) : Vals :=
  ((S.zip A).find? (·.1 = j)).elim 0 fun y => unpack f y.2
def fitOf (j : Party G) (f : Form) (x y : Bytes) : ℕ → Vals := let S := (G.members (G.committee j)).sort (· ≤ ·)
  ((cutBy (S.map fun _ => (f, 0)) x).bind fun A => (cutBy ((S.filter (· ≠ j)).map fun _ => ([], 32)) y).bind fun _ =>
    fit G.point (G.members (G.committee j)) (G.f (G.committee j)) (heardAt f S A)).getD 0
theorem fitted_echo {name : String} (x y : Bytes) (h : (Task.keygen (G.committee j) : Task G).rounds.getD n [] =
    [.echo name ((G.members (G.committee j)).sort (· ≤ ·)) ((G.members (G.committee j)).sort (· ≤ ·)) f]) : fittedAt j n x y = fitOf j f x y := by
  unfold fittedAt Approvals.Trace.fitted fitOf
  dsimp only
  generalize e : (G.members (G.committee j)).sort (· ≤ ·) = S at h
  have nd : S.Nodup := e ▸ sort_nodup ..
  have mem : j ∈ S := by simp [← e, Setup.members]
  have z : (S.map some ++ [none]).zip (S.map fun _ => (f, 0)) = S.map fun i => (some i, (f, 0)) := by
    rw [← List.append_nil (S.map fun _ => (f, 0)), List.zip_append (by simp), List.zip_map']; simp
  have s (p : Party G → Bool) (u : ∀ i, p i = decide (i ≠ j)) : S.filter p = S.filter (· ≠ j) := by rw [funext u]
  simp only [Link.cut, Link.fields, if_true, h, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.senders, Field.common, Field.entry,
    ite_self, z, Field.sources, Field.targets, List.map_map, Function.comp_def, Field.pieceAt, Field.piece, Bool.false_eq_true, if_false]
  rw [s _ fun i => by simp [nd.mem_erase_iff, mem, eq_comm]]
  congr 1
  cases cutBy (S.map fun _ => (f, 0)) x with
  | none => rfl
  | some A =>
    cases cutBy ((S.filter (· ≠ j)).map fun _ => ([], 32)) y with
    | none => rfl
    | some B =>
      change fit _ _ _ _ = fit _ _ _ _
      congr 1; funext i
      simp only [Link.common, Cut.listed, heardAt, List.zip_map_left, List.find?_map, Function.comp_def, Prod.map]
      simp only [Option.some.injEq, Bool.false_eq_true, not_false_eq_true, and_true]
      cases List.find? _ (S.zip A) <;> simp [Field.entry]
theorem map_heard {X : Type} (g : Party G → X) : ∀ {S : List (Party G)} {A : List Bytes}, S.Nodup → S.length = A.length →
    (S.zip A).map (fun y => (g y.1, unpack f y.2)) = S.map fun i => (g i, heardAt f S A i)
  | [], _, _, _ => rfl
  | _ :: _, [], _, e => by simp at e
  | i :: S, y :: A, h, e => by
    rw [List.nodup_cons] at h
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, map_heard g h.2 (by simpa using e)]
    congr 1
    · simp [heardAt]
    · exact List.map_congr_left fun x u => by
        have : i ≠ x := fun q => h.1 (q ▸ u)
        simp [heardAt, this]
theorem cut_length {l : List (Form × ℕ)} {x : Bytes} {A} (h : cutBy l x = some A) : A.length = l.length := by
  unfold cutBy at h; dsimp only at h; split_ifs at h
  rw [← Option.some.inj h, Byte.length_pieces, List.length_map]

abbrev coefs (j : Party G) : Cost.Rep (ℕ → Vals) := lower (G.f (G.committee j) + 1) (short 2048)
theorem evSame' {X : Type} {x : X} {r : Cost.Rep X} (h : Ev E v S (many seat 128) c m) (h' : Ev E v x r c' m') :
    Ev E v (S.map fun _ => x) (many r 128) (walk c (.num 0) (.pair (atCell (.comp c' .fst)) (.comp .snd .fst))) (m + 128 * (m' + 50) + 20) :=
  ((h.revMap (f := fun _ => x) fun z => h'.inRound).as fun _ u => by simpa [List.map_const'] using u).le (by
    rw [show Nat.size 128 = 8 from rfl]; omega)
theorem fitOf_made (k : Kit G) : Made (2 ^ 15) fun g => ∀ E β π [Lends E G k β π] (j : Party G) (f : Form) (x y : Bytes) u t a b,
    seat j u → form f t → (f.map (·.2)).sum ≤ 2048 → f.length ≤ 4 → sized β x a → sized β y b →
    Ev E (pair (pair (pair u t) a) b) (fitOf j f x y) (coefs j) g (2 ^ 43 + 20000 * β + 2 ^ 8 * π) :=
  ⟨_, fun E β π L j f x y u t a b h₁ h₂ e₁ e₂ h₃ h₄ => by
    have : Has seat j u := ⟨h₁⟩; have : Has (sized β) x a := ⟨h₃⟩; have : Has (sized β) y b := ⟨h₄⟩
    obtain ⟨S, eS⟩ : ∃ S, S = (G.members (G.committee j)).sort (· ≤ ·) := ⟨_, rfl⟩
    have nd : S.Nodup := eS ▸ sort_nodup ..
    have hf : Byte.heft f ≤ 4 := by have := (Byte.heft_count f).1; omega
    have zero {v} : Ev E v (0 : ℕ → Vals) (coefs j) (.num 0) 1 := ⟨_, _, rfl, fun _ _ => (get_zero _).symm ▸
      ⟨(Blank.out (r := vals) (x := 0)).1, fun _ _ => rfl⟩, le_rfl⟩
    have inner (s d : Val) (hs : many seat 128 S s) (hd : upto 63 (G.f (G.committee j)) d) :=
      let V := pair (pair (pair (pair (pair u t) a) b) s) d
      have : Has (many seat 128) S s := ⟨hs⟩
      have F : Ev E V (f, 0) padded (.pair (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) (.num 0)) 11 :=
        ⟨_, _, rfl, ⟨h₂, rfl, Nat.zero_le _⟩, le_rfl⟩
      have F₀ : Ev E V f form (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 := ⟨_, _, rfl, h₂, le_rfl⟩
      have Q : Ev E V (([], 32) : Form × ℕ) padded (.pair (.num 0) (.num 32)) 9 :=
        ⟨_, _, rfl, ⟨⟨many_nil.2 rfl, by simp, by simp⟩, rfl, by decide⟩, by decide⟩
      have A := ((evSame' (Ev.want : Ev E V S (many seat 128) _ _) F).two (Ev.want : Ev E V x (sized β) _ _)).comp
        (e' := cutBy (S.map fun _ => (f, 0)) x) (r' := maybe (many (sized (2 ^ 28)) 128)) (c' := Byte.cutBy_made.code)
        (m' := 128 * (2 ^ 33 + 2 ^ 31 + 32 * β) + 2 ^ 19 + 5700 * β) fun _ ⟨p, q, e, g, g'⟩ => by
          subst e; have := g.1
          exact (Byte.cutBy_made.spec E β _ x p q (g.le (by omega)) g').mono (fun _ o => by
            cases e : cutBy (S.map fun _ => (f, 0)) x <;> rw [e] at o
            exacts [o, ⟨o.1, o.2.le (o.2.1.trans this)⟩]) (by have := Nat.mul_le_mul_right (2 ^ 33 + 2 ^ 31 + 32 * β) this; omega)
      have B := ((evSame' (Ev.want : Ev E V (S.filter (· ≠ j)) (many seat 128) _ _) Q).two (Ev.want : Ev E V y (sized β) _ _)).comp
        (e' := cutBy ((S.filter (· ≠ j)).map fun _ => ([], 32)) y) (r' := maybe any) (c' := Byte.cutBy_made.code)
        (m' := 128 * (2 ^ 33 + 2 ^ 31 + 32 * β) + 2 ^ 19 + 5700 * β) fun _ ⟨p, q, e, g, g'⟩ => by
          subst e; have := g.1
          exact (Byte.cutBy_made.spec E β _ y p q (g.le (by omega)) g').mono (fun _ o => by
            cases e : cutBy ((S.filter (· ≠ j)).map fun _ => ([], 32)) y <;> rw [e] at o
            exacts [o, ⟨o.1, trivial⟩]) (by have := Nat.mul_le_mul_right (2 ^ 33 + 2 ^ 31 + 32 * β) this; omega)
      Judge.ev_cases (y := fitOf j f x y) (r' := coefs j) (m' := 2 ^ 42 + 2 ^ 41 + 2 ^ 39 + 9800 * β + 2 ^ 7 * π) A
        (fun o => (zero.as fun _ g => by rw [fitOf, ← eS, o]; exact g).le (by omega)) fun z o =>
        (Judge.ev_cases (y := fitOf j f x y) (r' := coefs j) (m' := 2 ^ 42 + 2 ^ 40 + 2 ^ 7 * π) B.inRound
          (fun o' => (zero.as fun _ g => by rw [fitOf, ← eS, o, o']; exact g).le (by omega)) fun z' o' =>
          have P := Judge.ev_spots (κ := k) (Ev.want : Ev E (pair V z.w) S (many seat 128) _ _)
          have Z := (inferInstance : Ev E (pair V z.w) (S.zip z.a) (many (Cost.both Judge.placed (sized (2 ^ 28))) _) _ _)
          have R := (Z.revMap (f := fun y => ((y.1, G.point y.1), unpack f y.2)) (s := Cost.both node (short 2048)) fun i =>
            ev_pair (⟨_, 3, rfl, i.ok.1, le_rfl⟩ : Ev E (pair (pair V z.w) i.w) (i.a.1, G.point i.a.1) node (.comp .fst .snd) 3)
              (((F₀.inRound.inRound.two (⟨_, 3, rfl, i.ok.2, le_rfl⟩ : Ev E (pair (pair V z.w) i.w) i.a.2 (sized (2 ^ 28)) (.comp .snd .snd) 3)).comp
                (e' := unpack f i.a.2) (r' := short 2048) (c' := Byte.unpackBy_made.code)
                (m' := 2 ^ 35 + 2 ^ 32) fun _ ⟨p, q, e, g, g'⟩ => by
                  subst e
                  exact ((Byte.unpackBy_made.spec E _ f i.a.2 p q g g').as (r' := short 2048) fun _ o =>
                    ⟨o.1, fun n l => Byte.unpack_far f _ n (e₁.trans l)⟩).le
                    (by omega)))).as
            (e' := S.reverse.map fun i => ((i, G.point i), heardAt f S z.a i)) (r' := many (Cost.both node (short 2048)) 128) fun _ g => by
              rw [map_heard (fun i => (i, G.point i)) nd (by rw [cut_length o, List.length_map]), ← List.map_reverse] at g
              exact g.le (by simpa using hs.1)
          have T := ev_fitShort (L := S.reverse) (S := G.members (G.committee j)) (x := G.point) (f := G.f (G.committee j)) (N := 2048)
            ⟨List.nodup_reverse.2 nd, fun _ => by simp [eS]⟩ ((L.ok.1.2 _).1.injOn) (fun i _ => Programs.point_le i) (by
              have := ((L.ok.1.2 (G.committee j)).2.2.resolve_left (Manned.out (G := G)).ne_empty); unfold Setup.f; omega) (by decide)
            (ev_pair R (⟨_, 3, rfl, hd, le_rfl⟩ : Ev E (pair V z.w) (G.f (G.committee j)) (upto 63) (.comp .snd .fst) 3))
          ((Ev.caseOption (·.getD 0) T zero fun i => ev_snd i.ok).inRound.as fun _ g => by rw [fitOf, ← eS, o, o']; exact g).le (by
            simp only [show Nat.size 128 = 8 from rfl]; omega)).le (by
          simp only [show Nat.size 128 = 8 from rfl]; omega)
    have g := (((Ev.want : Ev E (pair (pair (pair u t) a) b) (G.members (G.committee j)) seatSet _ _).as (e' := S) (r' := many seat 128) fun _ q =>
      eS ▸ q.1 ▸ many_seats (by simpa using card_on _)).keep (y := fitOf j f x y) (r' := coefs j) fun s hs =>
        (Ev.want : Ev E (pair (pair (pair (pair u t) a) b) s) (G.f (G.committee j)) (upto 63) _ _).keep (y := fitOf j f x y) (r' := coefs j)
          fun d hd => inner s d hs hd)
    exact g.le (by omega),
    Sized.out.trans (by decide +kernel)⟩
abbrev heard (β : ℕ) : Cost.Rep (Party G × Bytes × Bytes) := Cost.both seat (Cost.both (sized β) (sized β))
theorem evFitOf [Lends E G k β π] {x : Party G × Bytes × Bytes} (h : heard β x w) (h' : Ev E w f form c m) (e : (f.map (·.2)).sum ≤ 2048)
    (e' : f.length ≤ 4) : Ev E w (fitOf x.1 f x.2.1 x.2.2) (coefs x.1) (.comp (fitOf_made k).code (.pair (.pair (.pair .fst c) (.comp .fst .snd))
      (.comp .snd .snd))) (m + 2 ^ 43 + 20000 * β + 2 ^ 8 * π + 20) :=
  (((((⟨_, 1, rfl, h.1, le_rfl⟩ : Ev E w x.1 seat .fst 1).two h').two (⟨_, 3, rfl, h.2.1, le_rfl⟩ : Ev E w x.2.1 (sized β) (.comp .fst .snd) 3)).two
    (⟨_, 3, rfl, h.2.2, le_rfl⟩ : Ev E w x.2.2 (sized β) (.comp .snd .snd) 3)).comp fun _ ⟨_, b, e₁, ⟨_, a, e₂, ⟨u, t, e₃, p₁, p₂⟩, p₃⟩, p₄⟩ =>
      e₁ ▸ e₂ ▸ e₃ ▸ (fitOf_made k).spec E β π x.1 f x.2.1 x.2.2 u t a b p₁ p₂ e e' p₃ p₄).le (by omega)
theorem keyAt_made (k : Kit G) : Made (2 ^ 15 + 2 ^ 13) fun g => ∀ E β π [Lends E G k β π] (x : Party G × Bytes × Bytes) w, heard β x w →
    Ev E w (keyAt x) (sized 300) g (2 ^ 43 + 2 ^ 30 + 20000 * β + 2 ^ 9 * π) :=
  ⟨_, fun E β π L x w h => by
    have F : Ev E w [(false, 12)] form (.pair (.pair (.num 0) (.num 12)) (.num 0)) 9 :=
      ⟨_, _, rfl, ⟨(many.cons ⟨⟨rfl, by decide⟩, rfl, by decide⟩ (many_nil.2 rfl : many _ 0 _ _)).le (by simp), by simp, by simp [long]⟩, by decide⟩
    have A := ev_at (x := 0) (evFitOf (k := k) h F (by simp) (by simp)) (ev_num 0 1) (by omega)
    have g := A.once (f := fun y : Vals => rhoOf fun l => (y l).1) (r' := sized 300) (m' := 2 ^ 23) fun y =>
      have B : Ev E y.w (fun l : Fin 12 => (y.a l).1) (table fp) _ _ :=
        have : Has (table twin) y.a y.w := ⟨y.ok.1.1⟩
        (ev_fin_fits (ev_upto (N := 12) (by decide)) fun i => ev_fp Ev.wantCode).as fun _ u => u.1
      ((ev_pair B (evEnd.as (e' := ()) (r' := any) fun _ _ => trivial)).comp (Late.rhoOf_made.spec E _)).mono (fun _ => sized_le (by decide))
        (by decide +kernel : _ ≤ 2 ^ 23)
    unfold keyAt; rw [fitted_echo (name := "omega") (f := [(false, 12)]) _ _ rfl]
    exact g.le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem vectorAt_made (k : Kit G) : Made (2 ^ 15 + 2 ^ 13) fun g => ∀ E β π [Lends E G k β π] (x : Party G × Bytes × Bytes) w, heard β x w →
    Ev E w (vectorAt x) (sized (2 ^ 16)) g (2 ^ 43 + 2 ^ 30 + 20000 * β + 2 ^ 9 * π) :=
  ⟨_, fun E β π L x w h => by
    have : Has _ x w := ⟨h⟩
    have W : Ev E w (G.f (G.committee x.1) + 1) (upto (63 + 1)) _ _ := Ev.want
    have l : (1536 + (G.f (G.committee x.1) + 1) - 1) / (G.f (G.committee x.1) + 1) ≤ 1536 := Nat.div_le_of_le_mul (by
      have := Nat.mul_le_mul_right 1536 (Nat.le_add_left 1 (G.f (G.committee x.1))); rw [Nat.add_mul]; omega)
    have W' : Ev E w (G.f (G.committee x.1) + 1) (sized 8) _ _ := W.as fun _ u => sized_le (by decide +kernel) (upto_sized u)
    have N : Ev E w ((1536 + (G.f (G.committee x.1) + 1) - 1) / (G.f (G.committee x.1) + 1)) (sized _) _ _ := Ev.wantCode
    generalize e : (1536 + (G.f (G.committee x.1) + 1) - 1) / (G.f (G.committee x.1) + 1) = n at l N
    have F : Ev E w [(false, n), (false, 2), (false, 21), (true, 21)] form _ _ := (((ev_num 0 1).two N).two (⟨_, _, rfl, rfl, by decide⟩ :
        Ev E w () (fun _ u => u = code [(false, 2), (false, 21), (true, 21)]) (.pair (.pair (.num 0) (.num 2)) (.pair (.pair (.num 0) (.num 21))
          (.pair (.pair (.num 1) (.num 21)) (.num 0)))) 32)).as fun _ ⟨_, _, e₁, ⟨_, _, e₂, p, p'⟩, q⟩ => by
      subst e₁ e₂ q; rw [p.1, p'.1]
      exact ⟨(many.cons ⟨⟨rfl, show 1 ≤ 2 by decide⟩, rfl, l.trans (by decide)⟩ (many.cons ⟨⟨rfl, by decide⟩, rfl, by decide⟩ (many.cons ⟨⟨rfl, by decide⟩, rfl, by decide⟩
        (many.cons ⟨⟨rfl, by decide⟩, rfl, by decide⟩ (many_nil.2 rfl : many _ 0 _ _))))).le (by simp), by simp, by simp [long]; omega⟩
    have g := (ev_pair (evFitOf (k := k) h F (by simp; omega) (by simp)) W).comp (e' := vectorAt x) (r' := sized (2 ^ 16)) (m' := 2 ^ 28) fun u p => by
      unfold vectorAt; dsimp only at p ⊢
      rw [fitted_echo (name := "T") (f := [(false, n), (false, 2), (false, 21), (true, 21)]) _ _ (e ▸ rfl)]
      unfold coefs at p
      generalize fitOf x.1 _ x.2.1 x.2.2 = y, G.f (G.committee x.1) = o at p ⊢
      have : Var u y (lower (o + 1) vals) .fst 1 := ⟨fun _ => ⟨_, _, rfl, fun i q => ⟨(p.1 i q).1, fun a b => (p.1 i q).2 a (le_trans (by decide) b)⟩, le_rfl⟩⟩
      have : Var u (o + 1) (upto (63 + 1)) .snd 1 := ⟨fun _ => ⟨_, _, rfl, p.2, le_rfl⟩⟩
      have (i : Cost.Held (sized (wd (6 * 256)) : Cost.Rep (Fin (6 * 256)))) : Ev E (pair u i.w) (y (i.a % (o + 1))) _ _ _ :=
        ev_at inferInstance Ev.wantCode (Nat.mod_lt _ o.succ_pos)
      have B : Ev E u (fun i : Fin (6 * 256) => (y (i % (o + 1)) (i / (o + 1))).1) (table fp) _ _ :=
        (ev_fin_fits (ev_upto (N := 6 * 256) (by decide)) fun i => have := this i; ev_fp Ev.wantCode).as fun _ u => u.1
      exact ((ev_pair B (evEnd.as (e' := ()) (r' := any) fun _ _ => trivial)).comp (Late.reduced_made.spec E _)).mono
        (fun _ => sized_le (by decide)) (by decide +kernel)
    exact g.le (by simp only [show wd 63 = 7 ∧ wd 1 = 2 ∧ wd 1536 = 12 by decide +kernel]; norm_num; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Gate
