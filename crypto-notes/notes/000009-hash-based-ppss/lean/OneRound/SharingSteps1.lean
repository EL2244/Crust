import OneRound.FalseKey
import OneRound.SharingAlgebra

/-! The one-round protocol with a fixed oracle, and false keys. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

open Scheme.Game

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] [Fintype F]
  {π : Params Y Server F}

abbrev Coins₀ (π : Params Y Server F) (Key : Type) := F × Poly F (π.T - 1) × Poly F π.f₀ × (Name π → Key)

abbrev Calls (π : Params Y Server F) (V Key : Type) := Oracle (Value π V Key)

/-- What the set-up gives to the server `k`. -/
noncomputable def stored (C : V) (pw : F) (r : Coins₀ π Key) (k : Server) : Stored π V Key :=
  ⟨share π r.2.1 r.1 k, share π r.2.2.1 pw k, C, fun n => if Holds π k n then some (r.2.2.2 n) else none⟩

variable (o : Calls π V Key)

def Calls.pub : Oracle Y := fun x => o (.pub x)

/-- The values of the PRFs under the keys of the set-up. -/
def Calls.tab (key : Name π → Key) (ℓ : Label π) (n : Name π) : F := o (.prf n (key n) ℓ)

omit [Fintype Server] [Fintype F] in
theorem run_setup (pw : F) (r : Coins₀ π Key) :
    (setup π pw r).run o = ((o (.h₂ (r.1, pw))).2, stored (o (.h₂ (r.1, pw))).1 pw r) := Alg.run_bind _ _ _

omit [Fintype Server] [Field F] [Fintype F] in
@[simp] theorem run_pub {α : Type} (A : Alg Y α) : (pub π A).run o = A.run o.pub := Alg.run_sub _ _ _

/-- The prescribed value of the server `k`. -/
noncomputable def owed (tab : Label π → Name π → F) (pw : F) (r : Coins₀ π Key) (k : Server) (ℓ : Label π) (x : F) : F :=
  val π ℓ.1.1 (tab ℓ) k (share π r.2.1 r.1 k) (share π r.2.2.1 pw k) x

omit [Fintype F] in
theorem run_owed (C pw r k ℓ x) : (value π k (stored C pw r k) ℓ x).run o = owed (o.tab r.2.2.2) pw r k ℓ x :=
  run_value π o ..

/-- The tests of line 2 on the request. -/
def Opens (O : Oracle Y) (k : Server) (req : Req π) : Prop :=
  (∀ i, req.ℓ.2 i ≠ none ↔ i ∈ req.ℓ.1.1) ∧
    ∃ γ, req.ℓ.2 k = some γ ∧ (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω).run O = true

noncomputable def served (O : Oracle Y) (tab : Label π → Name π → F) (C : V) (pw : F) (r : Coins₀ π Key) (k : Server)
    (count : ℕ) (replied : Bool) (req : Req π) : Option (V × F) × ℕ × Bool :=
  if (replied = false ∧ count < π.B) ∧ Opens O k req then (some (C, owed tab pw r k req.ℓ req.x), count + 1, true)
  else (none, count, true)

omit [Fintype F] in
theorem run_served (C pw r k count replied req) : (serve π k (stored C pw r k) count replied req).run o =
    served o.pub (o.tab r.2.2.2) C pw r k count replied req := by
  unfold serve served Opens
  cases e : req.ℓ.2 k with
  | none => simp
  | some γ =>
    simp only [Alg.run_ite, Alg.run_bind', run_pub, run_owed, Alg.run_pure, Option.some.injEq, exists_eq_left']
    split_ifs <;> first | rfl | tauto

/-- The commitments and openings of line 1. -/
noncomputable def made (O : Oracle Y) (coins : Poly F π.f₀ × (Server → π.Com.Rand)) (S : Sets Server π.T) (pw : F)
    (k : Server) : Option (π.Com.Γ × π.Com.Opening) :=
  if k ∈ S.1 then some ((π.Com.commit (π.ctx S k) (share π coins.1 pw k) (coins.2 k)).run O) else none

noncomputable def label (O : Oracle Y) (coins : Poly F π.f₀ × (Server → π.Com.Rand)) (S : Sets Server π.T) (pw : F) :
    Label π := (S, fun k => (made O coins S pw k).map Prod.fst)

noncomputable def reqs (O : Oracle Y) (coins : Poly F π.f₀ × (Server → π.Com.Rand)) (S : Sets Server π.T) (pw : F)
    (k : Server) : Option (Req π) :=
  (made O coins S pw k).map fun m => ⟨label O coins S pw, share π coins.1 pw k, m.2⟩

omit [Fintype F] in
theorem run_fresh (S pw coins replies) : (next π (.fresh S) pw coins replies).run o =
    (.asked (label o.pub coins S pw) pw, reqs o.pub coins S pw, none) := by
  simp only [next, Alg.run_bind', Alg.run_each, Alg.run_ite, Alg.run_map, run_pub, Alg.run_pure]
  rfl

def hpt : Call π Key → Option (F × F)
  | .h₂ p => some p
  | _ => none

/-- The point of line 4. -/
noncomputable def cpt : Client π → (Server → Option (V × F)) → Option (F × F)
  | .asked ℓ pw, replies =>
    if ∃ C, ∀ k ∈ ℓ.1.1, (replies k).map Prod.fst = some C then
      some (∑ k ∈ ℓ.1.1, ((replies k).map Prod.snd).getD 0, pw)
    else none
  | _, _ => none

omit [Fintype F] in
theorem run_asked (hT : 0 < π.T) (ℓ pw' pw coins replies) : (next π (.asked ℓ pw') pw coins replies).run o =
    (.done, fun _ => none, some ((cpt (.asked ℓ pw') replies).bind fun y =>
      if ∀ k ∈ ℓ.1.1, (replies k).map Prod.fst = some (o (.h₂ y)).1 then some (o (.h₂ y)).2 else none)) := by
  obtain ⟨S, γ⟩ := ℓ
  simp only [next, cpt]
  split_ifs with h
  · obtain ⟨k, hk⟩ := card_pos.1 (hT.trans_eq S.2.symm)
    refine (Alg.run_bind _ _ _).trans ?_
    simp only [Alg.run_pure, h₂, Alg.run_query, Option.bind_some, Prod.mk.injEq, true_and, Option.some.injEq]
    refine if_congr ⟨fun e k hk => (h.choose_spec k hk).trans (congrArg _ e.symm), fun e => ?_⟩ rfl rfl
    exact Option.some.inj ((e k hk).symm.trans (h.choose_spec k hk))
  · rfl

/-- A waiting client has sent the requests of line 1, and no other client has requests under way. -/
def Link (O : Oracle Y) (coins : Poly F π.f₀ × (Server → π.Com.Rand)) :
    Option (Client π) → (Server → Option (Req π)) → Prop
  | some (.asked ℓ pw), sent => ℓ = label O coins ℓ.1 pw ∧ sent = reqs O coins ℓ.1 pw
  | _, sent => sent = fun _ => none

omit [Fintype Server] [Fintype F] in
theorem opens_reqs {O : Oracle Y} {coins S pw k} {req : Req π} (h : reqs O coins S pw k = some req) :
    k ∈ S.1 ∧ req.ℓ = label O coins S pw ∧ req.x = share π coins.1 pw k ∧ Opens O k req := by
  simp only [reqs, made] at h
  split_ifs at h with hk
  · obtain rfl := Option.some.inj h
    exact ⟨hk, rfl, rfl, fun i => by simp [label, made], _, by simp [label, made, hk], π.Com.complete ..⟩
  · simp at h

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key] {PRF : Key → Label π → Alg Y F}
  {M : Finset Server} {Cl D I : Type} [Fintype Cl] [Fintype D] {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ}

/-- The point of the set-up. -/
abbrev point (d : (game π V PRF M Cl word typed).Draw) : F × F := (d.2.2.1.1, word d.1)

variable (real : Bool) (d : (game π V PRF M Cl word typed).Draw)

theorem honest_serve : (honest o real d).serve = fun k _ =>
    served o.pub (o.tab d.2.2.1.2.2.2) (o (.h₂ (point d))).1 (word d.1) d.2.2.1 k := by
  funext k n a b req
  exact (congrArg (fun t : V × (Server → Stored π V Key) => (serve π k (t.2 k) a b req).run o) (run_setup o _ _)).trans
    (run_served ..)

theorem honest_key : (honest o real d).key = (o (.h₂ (point d))).2 := congrArg Prod.fst (run_setup o _ _)

theorem honest_fresh (c m S replies) : (honest o real d).next c m (.fresh S) replies =
    (.asked (label o.pub (d.2.2.2 c) S (typed m d.1)) (typed m d.1), reqs o.pub (d.2.2.2 c) S (typed m d.1), none) :=
  run_fresh o _ _ _ replies

theorem honest_asked (hT : 0 < π.T) (c m ℓ pw replies) : (honest o real d).next c m (.asked ℓ pw) replies =
    (.done, fun _ => none, some ((cpt (.asked ℓ pw) replies).bind fun y =>
      if ∀ k ∈ ℓ.1.1, (replies k).map Prod.fst = some (o (.h₂ y)).1 then some (o (.h₂ y)).2 else none)) :=
  run_asked o hT _ _ (typed m d.1) (d.2.2.2 c) _

theorem at_eq (A : (game π V PRF M Cl word typed).Adversary) : A.at o real d = A (if real then (o (.h₂ (point d))).2 else d.2.1)
    fun k => stored (o (.h₂ (point d))).1 (word d.1) d.2.2.1 k :=
  congrArg (fun t : V × (Server → Stored π V Key) => A (if real then t.1 else d.2.1) fun k => t.2 k) (run_setup o _ _)

variable {o real d}

theorem link_next (hT : 0 < π.T) (c m now replies) :
    Link o.pub (d.2.2.2 c) (some ((honest o real d).next c m now replies).1) ((honest o real d).next c m now replies).2.1 := by
  cases now with
  | fresh S => rw [honest_fresh]; exact ⟨rfl, rfl⟩
  | asked ℓ pw => rw [honest_asked _ _ _ hT]; rfl
  | done => rfl

/-- The replies of honest servers to a waiting client are the prescribed ones. -/
theorem from_owed {c ℓ pw sent replies} (link : Link o.pub (d.2.2.2 c) (some (.asked ℓ pw)) sent)
    (hf : (honest o real d).From c sent replies) {k rep} (hk : k ∉ M) (e : replies k = some rep) :
    rep = ((o (.h₂ (point d))).1, owed (o.tab d.2.2.1.2.2.2) (word d.1) d.2.2.1 k ℓ (share π (d.2.2.2 c).1 pw k)) := by
  obtain ⟨req, a, b, hs, e⟩ := hf k rep hk e
  obtain ⟨-, hℓ, hx, -⟩ := opens_reqs (link.2 ▸ hs :)
  simp only [honest_serve, served] at e
  split_ifs at e
  rw [← Option.some.inj e, hℓ, hx, ← link.1]

/-- A client that returns a key has met a point with the check value. -/
theorem accepts (hM : #M < π.T) {c m now sent replies k} (link : Link o.pub (d.2.2.2 c) (some now) sent)
    (hf : (honest o real d).From c sent replies) (e : ((honest o real d).next c m now replies).2.2 = some (some k)) :
    ∃ y, cpt now replies = some y ∧ o (.h₂ y) = ((o (.h₂ (point d))).1, k) := by
  cases now with
  | fresh S => rw [honest_fresh] at e; simp at e
  | done => exact nomatch e
  | asked ℓ pw =>
    rw [honest_asked _ _ _ (by omega)] at e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 (Option.some.inj e)
    split_ifs at e with all
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (hM.trans_eq ℓ.1.2.symm)
    obtain ⟨rep, hr, e'⟩ := Option.map_eq_some_iff.1 (all i hi)
    exact ⟨y, hy, Prod.ext (by rw [← e', from_owed link hf hi' hr]) (Option.some.inj e)⟩

variable [Nonempty V]

theorem Pr_col_le (hT : 0 < π.T) (A : (game π V PRF M Cl word typed).Adversary) (real : Bool) :
    Pr (fun ω : (game π V PRF M Cl word typed).Ω × (game π V PRF M Cl word typed).Draw => (A.at (oracle π PRF ω.1) real ω.2).Ever (honest (oracle π PRF ω.1) real ω.2).step
      (·.Within qS qH qU) (Col hpt cpt ω.1.2 (point ω.2)) (Run.init _)) ≤ (qH + qU) / Fintype.card V := by
  refine Pr_le_of_slices (A := Oracle Y × (game π V PRF M Cl word typed).Draw) (B := F × F → V × V)
    ⟨fun x => ((x.1.1, x.2), x.1.2), fun ω => ((ω.1.1, ω.2), ω.1.2), fun _ => rfl, fun _ => rfl⟩ (by positivity)
    fun ⟨O, d⟩ => ?_
  refine le_trans (Pr_mono fun h w => ?_) (Pr_col (qS := qS) (hpt := hpt) (cpt := cpt) (point d)
    (fun v => A.at (oracle π PRF (O, fun _ => v)) real d) (fun h => honest (oracle π PRF (O, h)) real d)
    (fun _ c => Link O (d.2.2.2 c)) (fun _ _ => rfl) (fun _ _ _ _ h => h)
    (fun h c m now _ replies _ _ => link_next hT c m now replies) ?_ ?_ ?_ ?_ ?_)
  · rw [at_eq] at w ⊢
    exact w
  · rintro h h' (y | y | y) e
    exacts [rfl, e y rfl, rfl]
  · intro h h' e
    refine ⟨?_, ?_, rfl⟩
    · rw [honest_serve, honest_serve]
      exact congrArg (fun v : V × V => fun k (_ : ℕ ⊕ Cl) => served _ _ v.1 (word d.1) d.2.2.1 k) e
    · rw [honest_key, honest_key]
      exact congrArg Prod.snd e
  · intro h h' c m now r e
    cases now with
    | fresh S => rw [honest_fresh, honest_fresh]; rfl
    | done => rfl
    | asked ℓ pw =>
      rw [honest_asked _ _ _ hT, honest_asked _ _ _ hT]
      cases e' : cpt (.asked ℓ pw) r with
      | none => rfl
      | some y => simp only [Option.bind_some, oracle, e y e']; congr!
  · rintro (y | y | y) e <;> simp [hpt] at e ⊢
  · intro h s c now link e
    cases now with
    | asked ℓ pw =>
      obtain ⟨C, all⟩ : ∃ C, ∀ k ∈ ℓ.1.1, (s.replies c k).map Prod.fst = some C := by simpa [cpt] using e
      obtain ⟨k, hk⟩ := card_pos.1 (hT.trans_eq ℓ.1.2.symm)
      refine ⟨⟨k, _, by rw [link.2]; simp [reqs, made, hk]; rfl, trivial⟩, fun k hk e => ?_⟩
      have := all k (by simpa [link.2, reqs, made] using hk)
      simp [Run.replies, e] at this
    | _ => simp [cpt] at e

theorem Pr_wrong (hM : #M < π.T) (A : (game π V PRF M Cl word typed).Adversary) (hA : Within A qS qH qU) (real : Bool) :
    Pr (fun ω => (result A real ω).2.wrong) ≤ (qH + qU) / Fintype.card V := by
  refine le_trans (Pr_mono fun ω w => ?_) (Pr_col_le (qS := qS) (by omega) A real)
  by_contra never
  rw [result_eq hA] at w
  refine not_wrong (H := honest (oracle π PRF ω.1) real ω.2)
    (Link := fun c => Link (Calls.pub (oracle π PRF ω.1)) (ω.2.2.2.2 c)) (fun _ => rfl) (fun _ _ _ h => h)
    (fun c m now _ replies _ _ => link_next (by omega) c m now replies)
    (fun c m now sent replies k link hf e ne => ?_) _ never w
  obtain ⟨y, hy, e⟩ := accepts hM link hf e
  refine ⟨y, hy, fun e' => ne ?_, (congrArg Prod.fst e :)⟩
  rw [honest_key, ← e', e]

end OneRound.Sharing
