import Cost.Proof.ShapeMore
import MoulinHelped.Counted.Proof.Programs.SafeUnder
import MoulinHelped.Counted.Proof.Programs.SeatParts
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Programs.Safe
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {G : Setup} {E : Library} {v : Val} {c : Code} {m β : ℕ} {l : Link G}

theorem at_held {x : ℕ ⊕ ℕ} {w : Val} (h : sized 310 x w ∧ x.elim id id < 2 ^ 300) : Cost.either cnt cnt x w := by
  obtain ⟨⟨rfl, -⟩, h⟩ := h
  cases x <;> exact ⟨rfl, rfl, size_le_of_lt h⟩
theorem seat_sized' [Fair G] (j : Party G) : seat j (code j) := ⟨rfl, seat_size j⟩
scoped instance [Fair G] [h : Ev E v l (link β) c m] : Ev E v l.party (seat) (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact seat_sized' _
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.task (task) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact h1
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.runBelow (Cost.either cnt cnt) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact at_held h3
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.keys (atSeats l.task cnt) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact h4.1
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.sid (sized 514) (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) :=
  h.place 4 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact sized_pack.2 ⟨rfl, by have := h5.1; omega⟩
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.ditherSalt (sized 514) (.comp (placeCode 5) c) (m + (2 * 5 + 1) + 1) :=
  h.place 5 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact sized_pack.2 ⟨rfl, by have := h5.2.1; omega⟩
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.seeds (many cnt 64) (.comp (placeCode 6) c) (m + (2 * 6 + 1) + 1) :=
  h.place 6 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact h6.1
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.runs (table cnt) (.comp (placeCode 7) c) (m + (2 * 7 + 1) + 1) :=
  h.place 7 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact h7.1
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.apart (many cnt 512) (.comp (placeCode 8) c) (m + (2 * 8 + 1) + 1) :=
  h.place 8 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact h8.1
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.n (cnt) (.comp (placeCode 9) c) (m + (2 * 9 + 1) + 1) :=
  h.place 9 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact h9
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.audited (picked) (.comp (placeCode 10) c) (m + (2 * 10 + 1) + 1) :=
  h.place 10 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact ⟨rfl, h10⟩
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.digest (sized 514) (.comp (placeCode 11) c) (m + (2 * 11 + 1) + 1) :=
  h.place 11 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact sized_pack.2 ⟨rfl, by have := h5.2.2; omega⟩
scoped instance [h : Ev E v l (link β) c m] : Ev E v l.fast (sized 2) (.comp (placeCode 12) c) (m + (2 * 12 + 1) + 1) :=
  h.place 12 fun _ ⟨_, _, _, _, _, _, _, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by subst e; exact ⟨rfl, Small.out l.fast⟩
theorem link_seat {w : Val} (h : link β l w) : l.task.Ok ∧ (l.runBelow.isLeft → l.party ∈ seats l.task) := let ⟨_, _, _, _, _, _, _, _, h1, h2, _⟩ := h; ⟨h1.2.1, h2⟩

theorem thin_size {r : Row} {w : Val} (h : thin r w) : w.size ≤ 7 := let ⟨_, _, l, _, e⟩ := h; e ▸ size_lt.2 (by omega)

section
variable {π n : ℕ} {δ φ ideal} {c' c'' : Code} {m' m'' : ℕ} {y : List Bytes} (h : Ev E v n cnt c m)
include h
theorem exLate {x : Bool} (h' : Ev E v y (sized (2 ^ 12)) c' m') (h'' : Ev E v x (sized 2) c'' m'') :
    Cost.Ex E δ (lowPort G β φ ideal) v (safely (.onlinePad n y x)) drawn
           (sendCode 1 (.pair (.num 22) (.pair c (.pair c' (.pair c'' (.num 0)))))) (m + m' + m'' + φ.sec + 2 ^ 13) :=
  exLe (exSec 5000 ((evTag 22).two (h.two (h'.two (h''.two evEnd)))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, p', _, _, rfl, ⟨rfl, p''⟩, rfl⟩
    exact ⟨⟨_, _, rfl, p, p'⟩, by have := p.2; have := p'.2; norm_num [Val.size, size_lit] at *; omega⟩)) (by
    norm_num [secFee, size_lit]; omega)
theorem exDraws {x : StreamId} (h' : Ev E v x (sized 52) c' m') : Cost.Ex E δ (lowPort G β φ ideal) v (safely (.draws n x)) drawn
    (sendCode 1 (.pair (.num 23) (.pair c (.pair c' (.num 0))))) (m + m' + φ.sec + 2 ^ 10) :=
  exLe (exSec 400 ((evTag 23).two (h.two (h'.two evEnd))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, ⟨rfl, p'⟩, rfl⟩
    exact ⟨⟨_, rfl, p⟩, by have := p.2; norm_num [Val.size, size_lit] at *; omega⟩)) (by norm_num [secFee, size_lit]; omega)
theorem exDith {r : Row} (h' : Ev E v y (sized (2 ^ 12)) c' m') (h'' : Ev E v r thin c'' m'') :
    Cost.Ex E δ (lowPort G β φ ideal) v (safely (.dither n y r)) (pairs 70)
           (sendCode 1 (.pair (.num 24) (.pair c (.pair c' (.pair c'' (.num 0)))))) (m + m' + m'' + φ.show + 2 ^ 13) :=
  exLe (exSec 5000 ((evTag 24).two (h.two (h'.two (h''.two evEnd)))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, p', _, _, rfl, p'', rfl⟩
    exact ⟨⟨_, _, _, rfl, p, p', p''⟩, by
      have := p.2; have := p'.2; have := thin_size p''; norm_num [Val.size, size_lit] at *; omega⟩)) (by
    norm_num [secFee, size_lit]; omega)
omit h in
theorem fix_size {x : Disclosure} {w : Val} (h : fix x w) : w.size ≤ 2 ^ 30 + 64 := by
  cases x with
  | draws s _ => obtain ⟨_, rfl, p, -⟩ := h; have := p.2; have := Small.out s; norm_num [tuple, Val.size] at *; omega
  | dither =>
    obtain ⟨_, _, _, rfl, p, p', p''⟩ := h
    have := p.2; have := thin_size p'; have := p''.2; norm_num [tuple, Val.size] at *; omega
theorem exShow {x : List Disclosure} {a : ℕ} (h' : Ev E v x (many fix a) c' m') (d : x.countP (· matches .dither ..) ≤ 1) (e : a ≤ 152 := by decide) :
    Cost.Ex E δ (lowPort G β φ ideal) v (safely (.disclose n x)) (sized 520) (sendCode 1 (.pair (.num 26) (.pair c (.pair c' (.num 0)))))
           (m + m' + φ.show + a * (2 ^ 30 + 65) + 2 ^ 10) :=
  have : Narrow' fix (2 ^ 30 + 64) := ⟨fun _ _ => fix_size⟩
  exLe (exSec (a * (2 ^ 30 + 65) + 400) ((evTag 26).two (h.two (h'.two evEnd))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, p', rfl⟩
    have := Narrow'.out _ _ p'
    exact ⟨⟨_, _, rfl, p, ⟨p'.le (p'.1.trans e), by omega⟩, d⟩, by have := p.2; (conv_lhs => norm_num [Val.size, size_lit]); omega⟩)) (by
    conv_lhs => norm_num [secFee, size_lit]
    omega)
end
variable (k : Kit G)

theorem spot_made : Made (2 ^ 13) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) i j (x : Use × Bool) a u w z,
    link β l a → seat i u → seat j w → sized 14 x z → Ev E (pair (pair (pair a u) w) z) (l.streamId i j x.1 x.2) (sized 52) c (2 ^ 21 + 4 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l i j x a u w z ha hu hw hz => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has seat i u := ⟨hu⟩
    have : Has seat j w := ⟨hw⟩
    have : Has (sized 14) x z := ⟨hz⟩
    exact Ev.le (Ev.tight (evPair Ev.wantCode (evPair Ev.wantCode (evPair Ev.wantCode Ev.wantCode))) (Small.out (α := StreamId) _))
      (by norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem evSpot {π} [Lends E G k β π] {i j : Party G} {x : Use × Bool} {c₁ c₂ c₃ m₁ m₂ m₃} (h : Ev E v l (link β) c m)
    (h₁ : Ev E v i seat c₁ m₁) (h₂ : Ev E v j seat c₂ m₂) (h₃ : Ev E v x (sized 14) c₃ m₃) : Ev E v (l.streamId i j x.1 x.2) (sized 52)
      (.comp (spot_made k).code (.pair (.pair (.pair c c₁) c₂) c₃)) (m + m₁ + 1 + m₂ + 1 + m₃ + 1 + (2 ^ 21 + 4 * π) + 1) :=
  (((h.two h₁).two h₂).two h₃).comp (by
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, p, p₁⟩, p₂⟩, p₃⟩; exact (spot_made k).spec E β π l i j x _ _ _ _ p p₁ p₂ p₃)
def one (l : Link G) (o i j : Party G) (P : Prop) [Decidable P] (x : Use × Bool) : Low G Drawn :=
  if x.1 = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] x.2)
  else if P then safely (.draws (l.runs o) (l.streamId i j x.1 x.2)) else pure 0
theorem one_made : Made (2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ ideal (l : Link G) o i j (P : Prop) [Decidable P] x a y u w g z,
    link β l a → seat o y → o ∈ seats l.task → seat i u → seat j w → sized 2 P g → sized 14 x z →
    Cost.Ex E δ (lowPort G β φ ideal) (pair (pair (pair (pair (pair a y) u) w) g) z) (one l o i j P x) drawn c (2 ^ 22 + 6 * π + φ.sec) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ ideal l o i j P _ x a y u w g z ha hy ho hu hw hg hz => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has (sized 2) P g := ⟨hg⟩
    have : Has seat o y := ⟨hy⟩
    have : Has seat i u := ⟨hu⟩
    have : Has seat j w := ⟨hw⟩
    have : Has (sized 14) x z := ⟨hz⟩
    apply exLe
    · apply exIte (Ev.test (p := x.1 = lit .online) inferInstance .rfl)
      · intro _
        exact exLate (evAt (b := 257) Ev.want Ev.want ho) (evLe (evCons (a := 514) Ev.want (evCons (a := 18) Ev.want
          (evCons (a := 18) Ev.want evNil)))) (Ev.wantCode.tight (Small.out _))
      · intro _
        apply exIte inferInstance
        · exact fun _ => exDraws Ev.want (evSpot k Ev.want Ev.want Ev.want Ev.want)
        · exact fun _ => exPure ⟨num 0, 1, (rfl : run E (.num 0) _ = _), ⟨fun i => by rw [get_zero]; exact ⟨rfl, by decide⟩, by decide⟩, le_rfl⟩
    · norm_num [wd_eq, size_lit, secFee, lit, code, Val.size]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem cast_made : Made 200 fun c => ∀ E (x y : Drawn) u w, drawn x u → drawn y w →
    Ev E (pair u w) (fun n => ((x n : Moulin.Fp), (y n : Fq))) (fits (2 ^ 29) (table twin)) c 7140000000 := by
  apply Exists.intro; refine ⟨fun E x y u w hu hw => ?_, ?_⟩
  · have : Has (table (sized 45)) x u := ⟨hu.1⟩
    have : Has (table (sized 45)) y w := ⟨hw.1⟩
    refine (ev_fin_fits (r := fits 70 twin) (N := 2 ^ 21) (d := .num (2 ^ 21)) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ fun i =>
      ((evCode (s := 45) (e := (x i.a : Moulin.Fp))).two (evCode (s := 24) (e := (y i.a : Fq)))).as ?_).mono
      (fun _ p => ⟨fun i => (p.1 i).1, p.2.trans (by norm_num)⟩) (by decide +kernel)
    rintro _ ⟨_, _, rfl, p, p'⟩
    exact ⟨⟨p, p'⟩, Nat.succ_le_succ (add_le_add p.2 p'.2)⟩
  · exact Sized.out.trans (by decide +kernel)
theorem arc_made : Made (2 ^ 17 + 2 ^ 12) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ ideal (l : Link G) o i j a y u w, link β l a → seat o y → o ∈ seats l.task →
    seat i u → seat j w → Cost.Ex E δ (lowPort G β φ ideal) (pair (pair (pair a y) u) w) (l.streamsFor o i j) arc c
      (272500000000 + 722 * π + 76 * φ.sec) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ ideal l o i j a y u w ha hy ho hu hw => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has seat o y := ⟨hy⟩
    apply exLe
    · apply Ex.from (((ev_id (E := E) (r := fun _ t => t = pair (pair (pair a y) u) w) (x := ()) rfl)).two
        (Ev.want (e := o ∈ l.task.partners l.party) (r := sized 2)))
      rintro _ ⟨_, g, rfl, rfl, hg⟩
      have K (x : Bool) (z : Held (sized 11 : Cost.Rep Use)) :=
        (one_made k).spec E β π δ φ ideal l o i j (o ∈ l.task.partners l.party) (z.a, x) a y u w g (pair z.w (code x)) ha hy ho hu hw hg
          ⟨by rw [z.ok.1]; rfl, Nat.succ_le_succ (add_le_add z.ok.2 (Small.out x))⟩
      apply exAs ((fun (v : List (Fin (2 ^ 21) → MoulinMajority.Twin)) u => v.getD (uses.idxOf u) 0) <$> uses.mapM fun u =>
        (fun x y n => ((x n : Moulin.Fp), (y n : Fq))) <$> one l o i j (o ∈ l.task.partners l.party) (u, false) <*>
          one l o i j (o ∈ l.task.partners l.party) (u, true)); · rfl
      apply exMap (exMapM (uses_made.spec E _) fun z => exSeq ((K false z).after (c' := .pair .fst (.pair .snd (.num 0))) rfl)
        (fun _ => (K true z).after (c' := .comp (.pair .fst (.pair .snd (.num 1))) .fst) rfl) fun x y =>
          evAfter (cast_made.spec E x.a y.a x.w y.w x.ok y.ok) (c' := .pair (.comp .snd .fst) .snd) rfl)
      intro z
      have := uses_made.spec E (pair (pair (pair (pair (pair a y) u) w) g) z.w)
      refine (evLooks (l := uses.zip z.a) (b := 11) (r := fits (2 ^ 29) (table twin)) (n := 38) Ev.want).as fun t p =>
        ⟨fun x => ?_, p.1.trans (by norm_num)⟩
      have q := p.2 x
      rw [lookup_zip _ (by simp [uses])] at q
      beta_reduce; rw [List.getD_eq_getElem?_getD]
      cases e : z.a[uses.idxOf x]? <;> rw [e] at q
      · rw [show t.get (code x).path = num 0 from q]; exact fun _ => by rw [get_zero]; exact ⟨⟨rfl, by decide⟩, rfl, by decide⟩
      · exact q.1
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem exArc {π δ φ ideal} [Lends E G k β π] {o i j : Party G} {c₁ c₂ c₃ m₁ m₂ m₃} (h : Ev E v l (link β) c m) (h₁ : Ev E v o seat c₁ m₁)
    (h₂ : Ev E v i seat c₂ m₂) (h₃ : Ev E v j seat c₃ m₃) (e : o ∈ seats l.task) : Cost.Ex E δ (lowPort G β φ ideal) v (l.streamsFor o i j) arc
      (.comp (arc_made k).code (.pair (.pair (.pair c c₁) c₂) c₃)) (272500000000 + 722 * π + 76 * φ.sec + (m + m₁ + m₂ + m₃ + 3) + 1) := by
  obtain ⟨_, _, e₀, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, p, p₁⟩, p₂⟩, p₃⟩, q⟩ := (((h.two h₁).two h₂).two h₃).out
  exact exLe (((arc_made k).spec E β π δ φ ideal l o i j _ _ _ _ p p₁ e p₂ p₃).after e₀) (by omega)
end MoulinHelped.Counted.Programs.Safe
