import OneRound.SharingSteps1

/-! Theorem 5(c), steps 1 and 2: the challenge bit and the honest recoveries. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

open Scheme.Game

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] [Fintype F]
  {π : Params Y Server F}

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key] {PRF : Key → Label π → Alg Y F}
  {M : Finset Server} {Cl D I : Type} [Fintype Cl] [Fintype D] {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ}

/-- Strings for the commitments to honest servers. -/
abbrev Strings (π : Params Y Server F) (Cl : Type) := Cl → ∀ S : Sets Server π.T, S.1 → F → π.Com.Γ

variable (o : Calls π V Key) (cm : Strings π Cl) (d : (game π V PRF M Cl word typed).Draw)

variable (M) in
noncomputable def made' (O : Oracle Y) (cm : ∀ S : Sets Server π.T, S.1 → F → π.Com.Γ)
    (coins : Poly F π.f₀ × (Server → π.Com.Rand)) (S : Sets Server π.T) (pw : F) (k : Server) :
    Option (π.Com.Γ × π.Com.Opening) :=
  if h : k ∈ S.1 then
    if k ∈ M then some ((π.Com.commit (π.ctx S k) (share π coins.1 pw k) (coins.2 k)).run O)
    else some (cm S ⟨k, h⟩ (share π coins.1 pw k), default)
  else none

/-- `parties` with the oracle fixed. -/
noncomputable def unread : (game π V PRF M Cl word typed).Plain where
  ask := o
  key := (o (.h₂ (point d))).2
  hide _ := d.2.1
  serve k n count replied req := match n with
    | .inl _ => served o.pub (o.tab d.2.2.1.2.2.2) (o (.h₂ (point d))).1 (word d.1) d.2.2.1 k count replied req
    | .inr _ =>
      if replied = false ∧ count < π.B then (some ((o (.h₂ (point d))).1, 0), count + 1, true) else (none, count, true)
  next c m now replies := match now with
    | .fresh S =>
      let made := made' M o.pub (cm c) (d.2.2.2 c) S (typed m d.1)
      let ℓ : Label π := (S, fun k => (made k).map Prod.fst)
      (.asked ℓ (typed m d.1),
        fun k => (made k).map fun a => ⟨ℓ, if k ∈ M then share π (d.2.2.2 c).1 (typed m d.1) k else 0, a.2⟩, none)
    | .asked ℓ pw =>
      (.done, fun _ => none, some (if pw = word d.1 ∧
        (∀ k ∈ ℓ.1.1, (replies k).map Prod.fst = some (o (.h₂ (point d))).1) ∧
        ∑ k ∈ ℓ.1.1 ∩ M, ((replies k).map Prod.snd).getD 0 =
          ∑ k ∈ ℓ.1.1 ∩ M, owed (o.tab d.2.2.1.2.2.2) (word d.1) d.2.2.1 k ℓ (share π (d.2.2.2 c).1 pw k)
        then some (o (.h₂ (point d))).2 else none))
    | .done => (.done, fun _ => none, none)

variable (A : (game π V PRF M Cl word typed).Adversary) (qS qH qU)

/-- The last state of `blind`. -/
noncomputable def last : (game π V PRF M Cl word typed).Run :=
  ((A.at o false d).drive (unread o cm d).step (·.Within qS qH qU) (.init _)).2

section
variable {X' : Type} {Y' : X' → Type} (call : ∀ x, Alg Y' (Value π V Key x))
  (commit : Cl → ∀ S : Sets Server π.T, S.1 → F → Alg Y' π.Com.Γ) (O : Oracle Y')

theorem plain_parties : (parties call commit d ((call (.h₂ (point d))).run O).2
      (stored ((call (.h₂ (point d))).run O).1 (word d.1) d.2.2.1)).plain O =
      unread (fun x => (call x).run O) (fun c S k x => (commit c S k x).run O) d := by
  refine Plain.ext rfl ?_ ?_ rfl rfl
  · funext k n a b req
    cases n with
    | inl => exact (Alg.run_sub ..).trans (run_served ..)
    | inr => exact Alg.run_ite ..
  · funext c m now r
    cases now with
    | done => rfl
    | fresh S =>
      have (k : Server) : (if h : k ∈ S.1 then
          if k ∈ M then some <$> (pub π (π.Com.commit (π.ctx S k) (share π (d.2.2.2 c).1 (typed m d.1) k)
            ((d.2.2.2 c).2 k))).sub call
          else (fun γ => some (γ, default)) <$> commit c S ⟨k, h⟩ (share π (d.2.2.2 c).1 (typed m d.1) k)
        else pure none).run O = made' M (Calls.pub fun x => (call x).run O) (fun S k x => (commit c S k x).run O)
          (d.2.2.2 c) S (typed m d.1) k := by
        unfold made'; split_ifs <;> simp
      simp only [Parties.plain, parties, unread, Alg.run_bind', Alg.run_each, Alg.run_pure, this]
    | asked ℓ pw =>
      simp only [Parties.plain, parties, unread, Alg.run_bind', Alg.run_each, Alg.run_pure, Alg.run_ite, Alg.run_sub,
        run_owed, sum_ite_mem, univ_inter]
      congr!

theorem run_blind : (blind A qS qH qU call commit d).run O =
    last qS qH qU (fun x => (call x).run O) (fun c S k x => (commit c S k x).run O) d A := by
  simp only [blind, Alg.run_bind', Alg.run_sub, run_setup, Alg.run_map, Parties.run_play, last, at_eq]
  erw [plain_parties]
  rfl

end

variable {o cm d A qS qH qU}

/-- The move queries `H₂` at the point of the set-up. -/
def Hit (d : (game π V PRF M Cl word typed).Draw) (_ : (game π V PRF M Cl word typed).Run) (x : (game π V PRF M Cl word typed).Move) : Prop := ∃ h, x = .query (.h₂ (point d)) h

/-- Exchanges the key of the set-up and the random key. -/
noncomputable def swap (ω : (game π V PRF M Cl word typed).Ω × (game π V PRF M Cl word typed).Draw) : (game π V PRF M Cl word typed).Ω × (game π V PRF M Cl word typed).Draw :=
  ((ω.1.1, Function.update ω.1.2 (point ω.2) ((ω.1.2 (point ω.2)).1, ω.2.2.1)),
    ω.2.1, (ω.1.2 (point ω.2)).2, ω.2.2.2)

theorem swap_swap (ω : (game π V PRF M Cl word typed).Ω × (game π V PRF M Cl word typed).Draw) : swap (swap ω) = ω := by simp [swap, point]

/-- Step 1: the two games agree until a hit or a second point with the check value. -/
theorem drive_swap (hM : #M < π.T) (ω : (game π V PRF M Cl word typed).Ω × (game π V PRF M Cl word typed).Draw)
    (never : ¬ (A.at (oracle π PRF ω.1) false ω.2).Ever (honest (oracle π PRF ω.1) false ω.2).step (·.Within qS qH qU)
      (fun s x => Col hpt cpt ω.1.2 (point ω.2) s x ∨ Hit ω.2 s x) (.init _)) :
    ((A.at (oracle π PRF (swap ω).1) true (swap ω).2).drive (honest (oracle π PRF (swap ω).1) true (swap ω).2).step
      (·.Within qS qH qU) (.init _)).1 =
    ((A.at (oracle π PRF ω.1) false ω.2).drive (honest (oracle π PRF ω.1) false ω.2).step
      (·.Within qS qH qU) (.init _)).1 := by
  obtain ⟨⟨O, H⟩, d⟩ := ω
  set o : Calls π V Key := oracle π PRF (O, H)
  set o' : Calls π V Key := oracle π PRF (swap ((O, H), d)).1
  set d' := (swap ((O, H), d)).2
  have val : o' (.h₂ (point d')) = ((o (.h₂ (point d))).1, d.2.1) := Function.update_self ..
  have off (y) (h : y ≠ point d) : o' (.h₂ y) = o (.h₂ y) := Function.update_of_ne h ..
  have view : A.at o' true d' = A.at o false d := by rw [at_eq, at_eq, val]; rfl
  have serve : (honest o' true d').serve = (honest o false d).serve := by rw [honest_serve, honest_serve, val]; rfl
  rw [view]
  refine (Alg.drive_rel (R := fun s s' => s' = s ∧ (honest o false d).Sound (fun c => Link o.pub (d.2.2.2 c)) s)
    (Le := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) ?_ ?_ _ _ _
    ⟨rfl, .init fun _ => rfl⟩ never rfl).1
  · rintro _ s x ⟨rfl, -⟩
    exact mt (Plain.within_congr _ _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => .rfl) (fun _ => .rfl) fun k n => by rw [serve]).1
  · rintro _ s x ⟨rfl, hs⟩ ok good -
    suffices h : (honest o' true d').step s x = (honest o false d).step s x by
      rw [h]
      exact ⟨rfl, ok, rfl, hs.step x (fun _ _ _ h => h) fun c m now _ r _ _ => link_next (by omega) c m now r⟩
    refine Plain.step_congr _ _ _ _ (fun y hy e => ?_) serve fun c m now e hc w => ?_
    · subst e
      obtain y | y | y := y
      exacts [rfl, off y fun e => good (.inr ⟨hy, by rw [e]⟩), rfl]
    · subst e
      have acc := fun k => accepts (m := m) (k := k) hM (hc ▸ (hs c).2) (hs.replies c)
      rw [Col, point_advance hc w] at good
      cases now with
      | done => exact ⟨rfl, by simp [Run.moved, honest, next]⟩
      | fresh S => rw [honest_fresh, honest_fresh]; exact ⟨rfl, by simp [Run.moved]; exact ⟨rfl, rfl⟩⟩
      | asked ℓ pw =>
        rw [honest_asked _ _ _ (by omega)] at acc
        rw [honest_asked _ _ _ (by omega), honest_asked _ _ _ (by omega), honest_key, honest_key, val]
        cases e : cpt (.asked ℓ pw) (s.replies c) with
        | none => exact ⟨rfl, by simp [Run.moved]⟩
        | some y =>
          simp only [e, Option.bind_some, Option.some.injEq, exists_eq_left'] at acc good ⊢
          by_cases hy : y = point d
          · subst hy
            rw [show o' (.h₂ (point d)) = _ from val]
            dsimp only
            split_ifs <;> simp [Run.moved, seen, honest]
          · rw [off y hy]
            split_ifs with all
            · exact (good (.inl ⟨hy, (congrArg Prod.fst (acc _ (ite_eq_left all)) :)⟩)).elim
            · simp [Run.moved, seen]

/-- The strings of the real commitments. -/
def real (O : Oracle Y) (d : (game π V PRF M Cl word typed).Draw) : Strings π Cl :=
  fun c S k x => ((π.Com.commit (π.ctx S k) x ((d.2.2.2 c).2 k)).run O).1

variable (M) in
noncomputable def blurReq (k : Server) (r : Req π) : Req π := if k ∈ M then r else ⟨r.ℓ, 0, default⟩

variable (M) in
noncomputable def blurRep (k : Server) (r : V × F) : V × F := if k ∈ M then r else (r.1, 0)

/-- The state without the shares, openings and values that pass between honest parties. -/
noncomputable def blur (s : (game π V PRF M Cl word typed).Run) : (game π V PRF M Cl word typed).Run :=
  { s with sent := fun c k => (s.sent c k).map (blurReq M k)
           inbox := fun c k => (s.inbox c k).map (Option.map (blurRep M k)) }

theorem blur_keep (s : (game π V PRF M Cl word typed).Run) (c k rep) : blur (s.keep c k rep) = (blur s).keep c k (rep.map (blurRep M k)) := by
  simp only [blur, Run.keep]
  congr 1
  funext c' k'
  by_cases hc : c' = c
  · subst hc
    by_cases hk : k' = k
    · subst hk; simp
    · simp [hk]
  · simp [hc]

theorem blur_waits (s : (game π V PRF M Cl word typed).Run) (c) : (blur s).Waits c ↔ s.Waits c := by simp [blur, Run.Waits]

theorem blur_tests (s : (game π V PRF M Cl word typed).Run) (c) : (blur s).Tests c ↔ s.Tests c := by
  simp only [blur, Run.Tests, and_true, ne_eq, Option.map_eq_none_iff, Option.map_eq_some_iff]
  exact and_congr ⟨fun ⟨k, _, r, h, _⟩ => ⟨k, r, h⟩, fun ⟨k, r, h⟩ => ⟨k, _, r, h, rfl⟩⟩ (by simp)

theorem blur_replies (s : (game π V PRF M Cl word typed).Run) (c k) : (blur s).replies c k = (s.replies c k).map (blurRep M k) := by
  simp only [blur, Run.replies, Option.map_eq_none_iff]
  split_ifs
  · rfl
  · obtain _ | _ | _ := s.inbox c k <;> rfl

theorem blur_moved (s : (game π V PRF M Cl word typed).Run) (c key r) :
    blur (s.moved c key r) = (blur s).moved c key (r.1, fun k => (r.2.1 k).map (blurReq M k), r.2.2) := by
  simp only [Run.moved, blur_tests]
  simp only [blur]
  congr 1
  · funext c' k; by_cases hc : c' = c <;> simp [hc]
  · funext c' k; by_cases hc : c' = c <;> simp [hc]
  · congr

variable (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (hM : #M < π.T)
include high nonzero hM

/-- The test of line 4 without `H₂`. -/
theorem asked_eq {c m ℓ pw sent replies} (link : Link o.pub (d.2.2.2 c) (some (.asked ℓ pw)) sent)
    (hf : (honest o false d).From c sent replies)
    (good : ∀ y, cpt (.asked ℓ pw) replies = some y → (o (.h₂ y)).1 = (o (.h₂ (point d))).1 → y = point d) :
    (unread o cm d).next c m (.asked ℓ pw) (fun k => (replies k).map (blurRep M k)) =
      (honest o false d).next c m (.asked ℓ pw) replies := by
  have acc := fun k => accepts (m := m) (k := k) hM link hf
  rw [honest_asked _ _ _ (by omega)] at acc ⊢
  have fst (k) : ((replies k).map (blurRep M k)).map Prod.fst = (replies k).map Prod.fst := by
    cases replies k <;> simp [blurRep, apply_ite Prod.fst]
  have snd : ∑ k ∈ ℓ.1.1 ∩ M, (((replies k).map (blurRep M k)).map Prod.snd).getD 0 =
      ∑ k ∈ ℓ.1.1 ∩ M, ((replies k).map Prod.snd).getD 0 :=
    sum_congr rfl fun k hk => by cases replies k <;> simp [blurRep, (mem_inter.1 hk).2]
  have sum (e : pw = word d.1) (all : ∀ k ∈ ℓ.1.1, (replies k).map Prod.fst = some (o (.h₂ (point d))).1) :
      ∑ k ∈ ℓ.1.1, ((replies k).map Prod.snd).getD 0 = d.2.2.1.1 ↔ ∑ k ∈ ℓ.1.1 ∩ M, ((replies k).map Prod.snd).getD 0 =
        ∑ k ∈ ℓ.1.1 ∩ M, owed (o.tab d.2.2.1.2.2.2) (word d.1) d.2.2.1 k ℓ (share π (d.2.2.2 c).1 pw k) := by
    have total : ∑ k ∈ ℓ.1.1, owed (o.tab d.2.2.1.2.2.2) (word d.1) d.2.2.1 k ℓ (share π (d.2.2.2 c).1 pw k) =
        d.2.2.1.1 := by simp only [owed, sum_val π high nonzero, e, sub_self, mul_zero, add_zero]
    rw [← total, ← sum_inter_add_sum_sdiff _ M, ← sum_inter_add_sum_sdiff ℓ.1.1 M,
      sum_congr (s₁ := ℓ.1.1 \ M) (g := fun k => owed (o.tab d.2.2.1.2.2.2) (word d.1) d.2.2.1 k ℓ
        (share π (d.2.2.2 c).1 pw k)) rfl fun k hk => ?_, add_left_inj]
    obtain ⟨rep, hr, -⟩ := Option.map_eq_some_iff.1 (all k (mem_sdiff.1 hk).1)
    rw [hr, from_owed link hf (mem_sdiff.1 hk).2 hr]
    rfl
  simp only [unread, fst, snd, Prod.mk.injEq, true_and, Option.some.injEq]
  split_ifs with h
  · have : cpt (.asked ℓ pw) replies = some (point d) := by
      simp only [cpt]
      rw [ite_eq_left ⟨_, h.2.1⟩, (sum h.1 h.2.1).2 h.2.2, h.1]
    rw [this, Option.bind_some, ite_eq_left h.2.1]
  · by_contra ne
    obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 (Ne.symm ne)
    obtain ⟨y, hy, hk⟩ := acc k (congrArg _ e)
    obtain rfl := good y hy (by rw [hk])
    rw [hy, Option.bind_some] at e
    split_ifs at e with all
    simp only [cpt] at hy
    rw [ite_eq_left ⟨_, all⟩] at hy
    obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj hy)
    exact h ⟨b, all, (sum b all).1 a⟩

theorem step_blur {s : (game π V PRF M Cl word typed).Run} {x} (hs : (honest o false d).Sound (fun c => Link o.pub (d.2.2.2 c)) s)
    (good : ¬ Col hpt cpt (fun y => o (.h₂ y)) (point d) s x) :
    (unread o (real o.pub d) d).step (blur s) x = (((honest o false d).step s x).1, blur ((honest o false d).step s x).2) := by
  cases x with
  | query => rfl
  | request k n req => simp only [Plain.step, honest_serve]; split_ifs <;> rfl
  | start c S =>
    simp only [Plain.step, show (blur s).client = s.client from rfl]
    split_ifs <;> rfl
  | refuse c k => simp only [Plain.step, blur_keep, Option.map_none]
  | reply c k rep =>
    simp only [Plain.step, show (blur s).inbox c k = none ↔ s.inbox c k = none by simp [blur]]
    split_ifs with h
    · simp [blur_keep, blurRep, show k ∈ M from h.1]
    · rfl
  | deliver c k =>
    simp only [Plain.step, show (blur s).sent c k = (s.sent c k).map (blurReq M k) from rfl,
      show (blur s).inbox c k ≠ none ↔ s.inbox c k ≠ none by simp [blur]]
    cases e : s.sent c k with
    | none => rfl
    | some req =>
      simp only [Option.map_some]
      split_ifs with h
      · rfl
      · have pass : Opens o.pub k req := by
          have link := (hs c).2
          rcases hc : s.client c with _ | _ | ⟨ℓ, pw⟩ | _ <;> rw [hc] at link
          exacts [(nomatch (congrFun link k).symm.trans e), (nomatch (congrFun link k).symm.trans e),
            (opens_reqs (link.2 ▸ e :)).2.2.2, (nomatch (congrFun link k).symm.trans e)]
        simp only [honest_serve, served, pass, and_true, unread, blur_keep,
          show (blur s).state = s.state from rfl, show (blur s).session = s.session from rfl]
        split_ifs
        · simp only [Option.map_some, blurRep, ite_eq_right (not_or.1 h).1]; rfl
        · rfl
  | advance c m =>
    simp only [Plain.step, show (blur s).client = s.client from rfl, blur_waits]
    cases hc : s.client c with
    | none => rfl
    | some now =>
      dsimp only
      split_ifs with w
      · rfl
      rw [blur_moved, honest_key, funext (blur_replies s c)]
      cases now with
      | done => rfl
      | asked ℓ pw =>
        rw [Col, point_advance hc w] at good
        rw [asked_eq high nonzero hM (hc ▸ (hs c).2) (hs.replies c) fun y hy e => by_contra fun ne => good ⟨y, hy, ne, e⟩,
          honest_asked _ _ _ (by omega)]
        rfl
      | fresh S =>
        have fst (k) : (made' M o.pub (real o.pub d c) (d.2.2.2 c) S (typed m d.1) k).map Prod.fst =
            (made o.pub (d.2.2.2 c) S (typed m d.1) k).map Prod.fst := by
          unfold made' made; split_ifs <;> rfl
        have : (unread o (real o.pub d) d).next c m (.fresh S) (fun k => (s.replies c k).map (blurRep M k)) =
            (.asked (label o.pub (d.2.2.2 c) S (typed m d.1)) (typed m d.1),
              fun k => (reqs o.pub (d.2.2.2 c) S (typed m d.1) k).map (blurReq M k), none) := by
          simp only [unread, fst, label, reqs, Prod.mk.injEq, true_and, and_true]
          funext k
          unfold made' made blurReq
          split_ifs <;> rfl
        rw [this, honest_fresh]
        refine Prod.ext (Prod.ext (funext fun k => ?_) rfl) rfl
        simp only [seen, Option.map_map]
        congr 1
        funext req
        simp only [Function.comp, blurReq]
        split_ifs <;> rfl

/-- Step 2: without a second point with the check value, a hit in the game is a hit in `blind`. -/
theorem hit_last (never : ¬ (A.at o false d).Ever (honest o false d).step (·.Within qS qH qU)
      (Col hpt cpt (fun y => o (.h₂ y)) (point d)) (.init _))
    (h : (A.at o false d).Ever (honest o false d).step (·.Within qS qH qU) (Hit d) (.init _)) :
    hit d (last qS qH qU o (real o.pub d) d A) = true := by
  have := (Alg.drive_rel (step' := (unread o (real o.pub d) d).step) (ok' := (·.Within qS qH qU))
    (R := fun s s' => s' = blur s ∧ (honest o false d).Sound (fun c => Link o.pub (d.2.2.2 c)) s)
    (Le := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) ?_ ?_ _ _ (.init _)
    ⟨rfl, .init fun _ => rfl⟩ never rfl).2.1
  · rw [last, this, hit, decide_eq_true_eq]
    refine h.drive (Q := fun s => Call.h₂ (point d) ∈ s.asked) (fun s x hs => ?_) ?_
    · rw [Plain.asked_step]
      split
      exacts [List.mem_cons_of_mem _ hs, hs]
    · rintro s _ ⟨_, rfl⟩
      exact List.mem_cons_self
  · rintro s _ x ⟨rfl, -⟩
    refine mt (Plain.within_congr _ _ s x (s' := blur s) rfl rfl rfl rfl rfl rfl (blur_waits s) (blur_tests s) fun k n => ?_).1
    rw [honest_serve]
    rfl
  · rintro s _ x ⟨rfl, hs⟩ ok good -
    rw [step_blur high nonzero hM hs good]
    exact ⟨rfl, ok, rfl, hs.step x (fun _ _ _ h => h) fun c m now _ r _ _ => link_next (by omega) c m now r⟩

theorem advantage_le [∀ x, Nonempty (Y x)] [Nonempty V] [Nonempty D] (hA : Within A qS qH qU) :
    advantage A ≤ (qH + qU) / Fintype.card V + Pr fun ω : (game π V PRF M Cl word typed).Ω × (game π V PRF M Cl word typed).Draw =>
      hit ω.2 (last qS qH qU (oracle π PRF ω.1) (real ω.1.1 ω.2) ω.2 A) = true := by
  refine (abs_Pr_sub_le_of_program (fun ω => (result A false ω).1) (fun ω => (result A true ω).1)
    (fun ω => (result A false ω).1) (fun _ => swap) (fun _ => id) (fun _ => Function.Involutive.injective swap_swap)
    (fun _ => Function.injective_id)
    (fun ω => ¬ (A.at (oracle π PRF ω.1) false ω.2).Ever (honest (oracle π PRF ω.1) false ω.2).step (·.Within qS qH qU)
      (fun s x => Col hpt cpt ω.1.2 (point ω.2) s x ∨ Hit ω.2 s x) (.init _)) (fun ω good => ?_) (fun _ _ => rfl) (· = true)).trans ?_
  · rw [result_eq hA, result_eq hA]
    exact drive_swap hM ω good
  · refine le_trans (Pr_mono fun ω h => ?_) ((Pr_or _ _).trans (add_le_add (Pr_col_le (qS := qS) (by omega) A false) le_rfl))
    by_contra never
    rw [not_or] at never
    exact (Alg.Ever.or (not_not.1 h)).elim never.1 fun h => never.2 (hit_last high nonzero hM never.1 h)

end OneRound.Sharing
