import Flurry.Proof.Base
import Common.Oracle
import Common.Prog
import Common.Basic
import Common.MLDSA
import Common.Laws
/-! # The last step: paths of acts at a fixed oracle, and what the simulator's calls read and keep -/
noncomputable section
open Common
namespace Flurry.Ending
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Z σ α β : Type} {V : Z → Type}

/-! ## Paths -/
/-- Each result of the act from the state s, at the fixed oracle g, meets P. -/
def Ho (g : (z : Z) → V z) (p : Act σ V α) (s : σ) (P : Option α → σ → Prop) : Prop :=
  ∀ r ∈ (Common.fixed g (p.run s)).support, P r.1 r.2
section
variable {g : (z : Z) → V z} {s : σ} {P : Option α → σ → Prop}
theorem of_pure {a r : α} (h : r ∈ (PMF.pure a).support) : r = a := (PMF.mem_support_pure_iff _ _).1 h
theorem Ho.of_eq {p : Act σ V α} {o : Option α} {s' : σ} (e : Common.fixed g (p.run s) = PMF.pure (o, s')) (h : P o s') :
    Ho g p s P := fun r hr => by rw [e] at hr; obtain rfl := of_pure hr; exact h
theorem Ho.mono {p : Act σ V α} {P' : Option α → σ → Prop} (h : Ho g p s P') (i : ∀ o s, P' o s → P o s) : Ho g p s P :=
  fun r hr => i _ _ (h r hr)
theorem Ho.seq {p : Act σ V β} {f : β → Act σ V α} {M : Option β → σ → Prop} (hp : Ho g p s M)
    (hs : ∀ a s', M (some a) s' → Ho g (f a) s' P) (hn : ∀ s', M none s' → P none s') : Ho g (p >>= f) s P := by
  intro r hr
  rw [act_run_bind, fx_bind] at hr
  obtain ⟨⟨o, s'⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  have := hp _ h1
  rcases o with _ | a
  · obtain rfl := of_pure h2; exact hn _ this
  · exact hs a s' this r h2
theorem Ho.pure (a : α) (h : P (some a) s) : Ho g (pure a) s P := .of_eq rfl h
/-- A first act whose result is known. -/
theorem Ho.known {p : Act σ V β} {f : β → Act σ V α} {a : β} {s' : σ}
    (e : Common.fixed g (p.run s) = PMF.pure (some a, s')) (h : Ho g (f a) s' P) : Ho g (p >>= f) s P :=
  .seq (M := fun o x => o = some a ∧ x = s') (.of_eq e ⟨rfl, rfl⟩)
    (fun _ _ e' => by obtain ⟨e1, rfl⟩ := e'; obtain rfl := Option.some.inj e1; exact h) fun _ e => nomatch e.1
theorem Ho.need {o : Option β} {f : β → Act σ V α} (hs : ∀ a, o = some a → Ho g (f a) s P) (hn : P none s) :
    Ho g (need o >>= f) s P :=
  .seq (M := fun o' x => o' = o ∧ x = s) (.of_eq rfl ⟨rfl, rfl⟩)
    (fun a _ e => by obtain ⟨e, rfl⟩ := e; exact hs a e.symm) fun _ e => e.2 ▸ hn
theorem Ho.test {p : Prop} {f : Unit → Act σ V α} (hs : p → Ho g (f ()) s P) (hn : P none s) :
    Ho g (test p >>= f) s P :=
  .need (fun _ e => hs (by by_contra h; simp [h] at e)) hn
theorem Ho.up {p : Prog Z V β} {f : β → Act σ V α} (h : ∀ a ∈ (Common.fixed g p).support, Ho g (f a) s P) :
    Ho g (up p >>= f) s P := by
  refine .seq (M := fun o x => (∃ a ∈ (Common.fixed g p).support, o = some a) ∧ x = s) (fun r hr => ?_)
    (fun a _ e => ?_) fun _ e => ?_
  · rw [up_run, fx_map] at hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨⟨a, ha, rfl⟩, rfl⟩
  · obtain ⟨⟨b, hb, e⟩, rfl⟩ := e; obtain rfl := Option.some.inj e; exact h _ hb
  · obtain ⟨⟨_, _, e⟩, -⟩ := e; nomatch e
theorem Ho.last {p : Act σ V α} (h : Ho g (p >>= Pure.pure) s P) : Ho g p s P := by rwa [bind_pure] at h
theorem Ho.sec {p : Act σ V α} {s : Mem G × σ} {P : Option α → Mem G × σ → Prop} (h : Ho g p s.2 fun o k => P o (s.1, k)) :
    Ho g (sec p) s P := fun r hr => by
  rw [sec_run, fx_map] at hr
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h a ha
/-- An act on the code's state, followed by the rest of a step. -/
theorem Ho.hook {p : Act σ V β} {f : β → Act (Mem G × σ) V α} {s : Mem G × σ} {P : Option α → Mem G × σ → Prop}
    {M : Option β → σ → Prop} (hp : Ho g p s.2 M) (hs : ∀ a k, M (some a) k → Ho g (f a) (s.1, k) P)
    (hn : ∀ k, M none k → P none (s.1, k)) : Ho g (Flurry.sec p >>= f) s P :=
  .seq (M := fun o x => x.1 = s.1 ∧ M o x.2) (.sec (hp.mono fun _ _ h => ⟨rfl, h⟩))
    (fun a x e => by obtain ⟨m, k⟩ := x; obtain ⟨rfl, e⟩ := e; exact hs a k e)
    fun x e => by obtain ⟨m, k⟩ := x; obtain ⟨rfl, e⟩ := e; exact hn k e
/-- A relation that each act keeps holds after all of them, and so does each act's own fact if later acts keep it. -/
theorem Ho.each {n : ℕ} {f : Fin n → Act σ V α} (L : σ → σ → Prop) (refl : ∀ s, L s s)
    (trans : ∀ a b c, L a b → L b c → L a c) (F : Fin n → α → σ → Prop) (keep : ∀ j v a b, F j v a → L a b → F j v b)
    (h : ∀ j s, Ho g (f j) s fun o s' => L s s' ∧ ∀ v, o = some v → F j v s') (s : σ) :
    Ho g (each n f) s fun o s' => L s s' ∧ ∀ v, o = some v → ∀ j, F j (v j) s' := by
  induction n generalizing s with
  | zero => exact .pure _ ⟨refl _, fun _ _ j => j.elim0⟩
  | succ n ih =>
    refine .seq (h 0 s) (fun a s1 h1 => .seq (ih (fun i => F i.succ) (fun i => keep i.succ) (fun i => h i.succ) s1)
      (fun v s2 h2 => .pure _ ⟨trans _ _ _ h1.1 h2.1, fun w e j => ?_⟩)
      fun s2 h2 => ⟨trans _ _ _ h1.1 h2.1, nofun⟩) fun _ h1 => ⟨h1.1, nofun⟩
    obtain rfl := Option.some.inj e
    refine Fin.cases ?_ (fun i => ?_) j
    · exact keep _ _ _ _ (h1.2 a rfl) h2.1
    · exact h2.2 v rfl i
theorem each_known {n : ℕ} {f : Fin n → Act σ V α} {v : Fin n → α}
    (h : ∀ j, Common.fixed g ((f j).run s) = PMF.pure (some (v j), s)) :
    Common.fixed g ((each n f).run s) = PMF.pure (some v, s) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (some x, s)) (funext fun j => j.elim0)
  | succ n ih =>
    rw [each_succ_run, act_run_bind, fx_bind, h 0, PMF.pure_bind]
    dsimp only
    rw [act_run_bind, fx_bind, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg (fun x => PMF.pure (some x, s)) (Fin.cons_self_tail v)
/-- The act keeps the state on each path. -/
def Still (g : (z : Z) → V z) (p : Act σ V α) : Prop := ∀ s, Ho g p s fun _ s' => s' = s
theorem Still.pure (a : α) : Still g (pure a : Act σ V α) := fun _ => .pure _ rfl
theorem Still.up (p : Prog Z V α) : Still g (up p : Act σ V α) := fun _ => .last (.up fun _ _ => .pure _ rfl)
theorem Still.get : Still g (get : Act σ V σ) := fun _ => .of_eq rfl rfl
theorem Still.bind {p : Act σ V β} {f : β → Act σ V α} (hp : Still g p) (hf : ∀ a, Still g (f a)) : Still g (p >>= f) :=
  fun s => .seq (hp s) (fun a _ e => e ▸ hf a _) fun _ e => e
theorem Still.map {p : Act σ V β} (f : β → α) (hp : Still g p) : Still g (f <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem Still.ite {c : Prop} [Decidable c] {p p' : Act σ V α} (hp : Still g p) (hp' : Still g p') :
    Still g (if c then p else p') := by split <;> assumption
theorem Still.each {n : ℕ} {f : Fin n → Act σ V α} (h : ∀ j, Still g (f j)) : Still g (each n f) := fun s =>
  (Ho.each (fun a b => b = a) (fun _ => rfl) (fun _ _ _ e e' => e'.trans e) (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun j s => (h j s).mono fun _ _ e => ⟨e, fun _ _ => trivial⟩) s).mono fun _ _ h => h.1
theorem Ho.still {p : Act σ V β} {f : β → Act σ V α} (hp : Still g p) (h : ∀ a, Ho g (f a) s P) (hn : P none s) :
    Ho g (p >>= f) s P := .seq (hp s) (fun a _ e => e ▸ h a) fun _ e => e ▸ hn
end

/-! ## The values of the hashes -/
abbrev Fn (G : Setting) := (z : Bytes ⊕ Own G) → Plain G z
variable (g : Fn G)
/-- The value of H at y, with the set points of K. -/
def hashAt (K : Kept G) (y : Bytes) : Out := (K.set y).getD (g (.inl y))
def padAt (st : Label G) (d : Dig) : Cover := g (.inr (.pad st d))
/-- The value of G at a context and an opening, with the written cells of K. -/
def cellAt (K : Kept G) (st : Label G) (sd : Seed) : Dig × Cover :=
  (K.cells (st, sd)).getD ((g (.inr (.g (.commit st sd)))).1, padAt g st (g (.inr (.g (.commit st sd)))).1)
def turnAt (kid : Dig) (D : Finset (Party G)) : Party G → ZMod 512 := byPlace D (g (.inr (.g (.turn kid))))
def Kept.note (K : Kept G) (x : GIn G ⊕ Bytes) (d : Dig) : Kept G := { K with log := (x, d) :: K.log }
/-- K' is K with more entries in the log. -/
def More (K K' : Kept G) : Prop := ∃ l, K' = { K with log := l ++ K.log }
theorem More.refl (K : Kept G) : More K K := ⟨[], rfl⟩
theorem More.trans {K K' K'' : Kept G} (h : More K K') (h' : More K' K'') : More K K'' := by
  obtain ⟨l, rfl⟩ := h; obtain ⟨l', rfl⟩ := h'; exact ⟨l' ++ l, by simp⟩
theorem More.note (K : Kept G) (x d) : More K (Kept.note K x d) := ⟨[_], rfl⟩
theorem More.mem {K K' : Kept G} (h : More K K') {e} (he : e ∈ K.log) : e ∈ K'.log := by
  obtain ⟨l, rfl⟩ := h; exact List.mem_append_right _ he
theorem More.hash {K K' : Kept G} (h : More K K') : hashAt g K' = hashAt g K := by obtain ⟨l, rfl⟩ := h; rfl
theorem More.cell {K K' : Kept G} (h : More K K') : cellAt g K' = cellAt g K := by obtain ⟨l, rfl⟩ := h; rfl
/-- The code of the last games. -/
abbrev code (A : Mat) (make : Maker) : Code G (Kept G) (Plain G) := guard (sim A (solo make))
variable {g} {A : Mat} {make : Maker} {K : Kept G}
theorem fx_readF (y : Bytes) (K : Kept G) :
    Common.fixed g (readH (fun y => call (Sum.inl y)) y K) = PMF.pure (hashAt g K y) := by
  unfold readH hashAt; cases K.set y <;> rfl
theorem fx_fips (y : Bytes) (K : Kept G) : Common.fixed g ((code A make).callH y K) =
    PMF.pure (hashAt g K y, Kept.note K (.inr y) (head (hashAt g K y))) := by
  unfold Code.callH; rw [fx_map]
  exact (congrArg (PMF.map _) (fx_readF y K)).trans (PMF.pure_map ..)
theorem fx_hide (st : Label G) (sd : Seed) (K : Kept G) : Common.fixed g (((code A make).callG (.commit st sd)).run K) =
    PMF.pure (some (cellAt g K st sd), Kept.note K (.inl (.commit st sd)) (cellAt g K st sd).1) := by
  have e : Common.fixed g (readG (V := fun _ : Bytes => Out) (.commit st sd) K) = PMF.pure (cellAt g K st sd) := by
    unfold readG cellAt; dsimp only; cases K.cells (st, sd) <;> rfl
  show Common.fixed g (_ <$> readG (V := fun _ : Bytes => Out) (.commit st sd) K) = _
  rw [fx_map, e, PMF.pure_map]; rfl
theorem fx_key (e : Opening G) (K : Kept G) : Common.fixed g (((code A make).callG (.key e)).run K) =
    PMF.pure (some (g (.inr (.g (.key e)))), Kept.note K (.inl (.key e)) (g (.inr (.g (.key e))))) := rfl
theorem fx_turns (k : Key G) (K : Kept G) :
    Common.fixed g (((code A make).turns k).run K) = PMF.pure (some (turnAt g k.kid k.D), K) := rfl
theorem fx_turnsOf (k : Key G) (s : σ) :
    Common.fixed g ((turnsOf k : Act σ (Plain G) _).run s) = PMF.pure (some (turnAt g k.kid k.D), s) := rfl
theorem more_H {x : GIn G} : Ho g ((code A make).callG x) K fun _ K' => More K K' := fun r hr => by
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((fx_map g _ _).symm ▸ hr :)
  dsimp only; cases mark x v
  · exact .refl _
  · exact .note ..
/-- The digest of a message under a key's bytes, with the two entries that it leaves in the log. -/
def Told (K : Kept G) (pk msg mu : Bytes) : Prop :=
  ∃ b b', (.inr pk, head b) ∈ K.log ∧ (.inr (take 64 b ++ msg), head b') ∈ K.log ∧ mu = take 64 b'
theorem Told.mono {K K' : Kept G} {pk msg mu} (h : Told K pk msg mu) (i : ∀ e ∈ K.log, e ∈ K'.log) : Told K' pk msg mu := by
  obtain ⟨b, b', h1, h2, h3⟩ := h; exact ⟨b, b', i _ h1, i _ h2, h3⟩
theorem ho_mu {pk msg : Bytes} : Ho g (liftM (muOf (code (G := G) A make).callH pk msg)) K fun o K' =>
    More K K' ∧ ∀ mu, o = some mu → Told K' pk msg mu := by
  refine .of_eq (s' := Kept.note (Kept.note K (.inr pk) (head (hashAt g K pk))) (.inr (take 64 (hashAt g K pk) ++ msg))
    (head (hashAt g K (take 64 (hashAt g K pk) ++ msg))))
    (o := some (take 64 (hashAt g K (take 64 (hashAt g K pk) ++ msg)))) ?_
    ⟨(More.note ..).trans (.note ..), fun mu e => ⟨_, _, List.mem_cons_of_mem _ (List.mem_cons_self ..),
      List.mem_cons_self .., (Option.some.inj e).symm⟩⟩
  rw [lift_run, fx_map]
  show PMF.map _ (Common.fixed g ((code A make).callH pk K >>= fun r => (code A make).callH (take 64 r.1 ++ msg) r.2 >>=
    fun r' => Pure.pure (take 64 r'.1, r'.2))) = _
  simp only [fx_bind, fx_fips, PMF.pure_bind, fx_pure, PMF.pure_map]
  rfl
theorem more_fips {y : Bytes} : Ho g (liftM ((code (G := G) A make).callH y)) K fun _ K' => More K K' :=
  .of_eq (by rw [lift_run, fx_map, fx_fips, PMF.pure_map]) (.note ..)
/-- The pads that pass are the values of the cells, and each input is logged with its digest. -/
theorem ho_pads {S : Finset (Party G)} {st : Party G → Label G} {sd : Party G → Seed} {d : Party G → Dig} :
    Ho g ((code A make).pads S st sd d) K fun o K' => More K K' ∧ ∀ pad, o = some pad → ∀ j, j ∈ S →
      cellAt g K' (st j) (sd j) = (d j, pad j) ∧ (.inl (.commit (st j) (sd j)), d j) ∈ K'.log := by
  refine Ho.each More .refl (fun _ _ _ => .trans) (fun j p K' => j ∈ S → cellAt g K' (st j) (sd j) = (d j, p) ∧
    (Sum.inl (GIn.commit (st j) (sd j)), d j) ∈ K'.log) (fun j v a b h m hj => ⟨by rw [m.cell]; exact (h hj).1, m.mem (h hj).2⟩)
    (fun j K => ?_) K
  split
  · refine .known (fx_hide ..) (.test (fun e => .pure _ ⟨.note .., fun v hv _ => ?_⟩) ⟨.note .., nofun⟩)
    obtain rfl := Option.some.inj hv
    exact ⟨by rw [← e]; rfl, e ▸ List.mem_cons_self ..⟩
  · rename_i h; exact .pure _ ⟨.refl _, fun _ _ hj => absurd hj h⟩
end Flurry.Ending
