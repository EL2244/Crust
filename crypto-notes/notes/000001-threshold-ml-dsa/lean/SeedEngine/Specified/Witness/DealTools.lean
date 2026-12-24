import SeedEngine.Specified.Proof.Dealer
import SeedEngine.Setup.Proof.DealerCalls
import SeedEngine.Setup.Witness.Base
/-! # Tools for the witnesses on deals

Bounds on the terms of solvers for a given environment, and the steps of an honest deal beside any source of names and keys. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Deal
open Finset Classical Common
open Function hiding eval
open Setup Setup.Setting Setup.Proof Dealing Specified.Proof.Deals
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd

section Terms
variable {Q O L K σ α : Type} {R : Q → Type} {RO : O → Type} {Y : L → Type}

theorem serve_silent {p : Prog (O ⊕ L) (Two RO Y) α} (h : p.Calls Sum.isRight 0) (ν : (l : L) → PMF (Y l)) (g : (l : L) → Y l) (T) :
    p.serve (keeps ν) T = (·, T) <$> p.via (Keyed.answering g) := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b (h b))
  | ask x k ih =>
    rcases x with y | l
    · exact congrArg (Prog.ask y) (funext fun b => ih b (h.2 b))
    · exact absurd h.1 (by simp)

/-- A solver that never asks its challenge has no advantage. -/
theorem prf_silent [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] (E : Env O RO) (F : K → (l : L) → Y l)
    {p : Prog (O ⊕ L) (Two RO Y) Prop} (h : p.Calls Sum.isRight 0) : Keyed.prf E F p = 0 := by
  have e (k : K) : p.via (Keyed.answering (F k)) = aside (fun l => unif (Y l)) p := by
    rw [aside, serve_silent h _ (F k), Functor.map_map]; exact (id_map _).symm
  simp only [Keyed.prf, e, Env.Pr, Env.law_sample_seq, PMF.bind_const, sub_self]

/-- The chance of a true result under a host. -/
def chance (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R Prop) (s : σ) : ℝ := (mean (lawWith h p s) fun r => ind r.1).toReal
theorem chance_not (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R Prop) (s : σ) : chance h (Not <$> p) s = 1 - chance h p s := by
  rw [eq_sub_iff_add_eq', chance, chance, mean_lawWith_map, ← ENNReal.toReal_add (mean_ne_top _ fun _ => ind_le_one _)
    (mean_ne_top _ fun _ => ind_le_one _), mean_ind_add_not, ENNReal.toReal_one]
theorem chance_le {Q' τ : Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)} {p p' s t}
    (e : mean (lawWith h p s) (fun r => ind r.1) ≤ mean (lawWith h' p' t) fun r => ind r.1) : chance h p s ≤ chance h' p' t :=
  ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) e
end Terms

variable {P : Setup.Setting} (D : Dealing P) {α : Type}

/-- The chance of a true result when names and keys of deals come from `μ`. -/
abbrev beside (μ : PMF (Lot P)) (A : D.Network Prop) : ℝ := chance (drawn μ (Hash.law D)) (opened D A) fun _ => none
/-- The call reads a pair key. -/
def reading : D.Post ⊕ P.Look → Bool
  | .inr (.read ..) => true
  | _ => false

theorem opened_map {β : Type} (f : α → β) (A : D.Network α) : opened D (f <$> A) = f <$> opened D A := by
  simp only [opened, serve_map, Functor.map_map]
theorem masters_not (A : D.Network Prop) : masters D (Not <$> A) = Not <$> masters D A := by
  simp only [masters_eq, opened_map, serve_map, Functor.map_map]

theorem pairs_silent {A : D.Network Prop} (h : A.Calls (reading D) 0) :
    prfTerms D.F (Fintype.card P.Id * Fintype.card P.H) (dealt Post.opens (dealtSimulator D) id A) = 0 :=
  sum_eq_zero fun n _ => prf_silent _ _ (dealerCalls P _ id D.F _ _ _ _ A n 0
    (h.of_le fun x => by rcases x with _ | _ | _ <;> exact id))

/-- For an environment that reads no pair key, the terms are at most the gap between derived keys and uniform ones. -/
theorem terms_le {A : D.Network Prop} {d : ℕ} (hd : A.Calls (Sum.elim Post.deals fun _ => false) d) (h : A.Calls (reading D) 0) :
    dealtTerms D A d ≤ beside D (derived D) A - beside D (unif (Lot P)) A := by
  have b := Many.many (F := D.derive) (Y := fun _ => P.K) (n := d) (masters D A) (masters_handles D hd)
  rw [terms_eq] at b
  have b' : ((underKeys (Y := fun _ => P.K) D.derive).law (masters D A) True).toReal =
      chance (ro fun _ => unif P.K) (masters D A) (fun _ => none) + prfTerms (Y := fun _ => P.K) D.derive d (masters D A) := b
  have c := chance_le ((derived_le D (Not <$> A)).trans_eq (underKeys_law ..))
  have e := chance_le (random_le D (Not <$> A))
  rw [masters_not, opened_map, chance_not, chance_not] at c e
  rw [underKeys_law] at b'
  rw [dealtTerms, pairs_silent D h, beside, beside]
  unfold chance at *
  linarith

/-- The real world lies near derived keys from below too. -/
theorem le_fresh {A : D.Network Prop} {d q : ℕ} (hd : A.Calls (Sum.elim Post.deals fun _ => false) d)
    (hq : A.Calls (Sum.elim Post.hashes fun _ => false) q) :
    beside D (derived D) A - d * (q + d) / Fintype.card D.Fresh ≤ dealtFresh D A := by
  have a := toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp))
    (fresh_le D ((numbered D (Not <$> A)).below (opened_deals D hd.map) (Nat.zero_add d).le) (opened_hashes D hq.map))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at a
  change chance _ _ _ ≤ chance _ _ _ + _ at a
  rw [opened_map, chance_not, chance_not] at a
  rw [fresh_eq, div_eq_mul_inv, beside]
  push_cast at a
  unfold chance at *
  linarith

/-- With one deal and no read of a pair key, the ideal world gives a true result at least as often as uniform names and keys do. -/
theorem le_ideal {A : D.Network Prop} (hd : A.Calls (Sum.elim Post.deals fun _ => false) 1) (h : A.Calls (reading D) 0) :
    beside D (unif (Lot P)) A ≤ (idealWith Post.opens (dealtSimulator D)).Pr A := by
  have e := dealer P _ id D.F _ _ Post.opens (dealtSimulator D) A
  rw [pairs_silent D h, add_zero] at e
  rw [← e]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (by simpa using uniform_le D hd)

/-! ## Steps beside any source of names and keys -/
section Steps
variable {σ : Type} (g : (c : (ℕ × P.Terms) ⊕ D.Hash) → σ → PMF (Two (fun _ => Lot P) (Hash.Ans D) c × σ)) {s : St P} {t : σ}

/-- One message. -/
abbrev post (c : D.Post) : D.Network c.Ans := .ask (.inl c) .ret
/-- The honest holders. -/
abbrev honestOf (τ : P.Terms) : Finset P.H := P.holders τ \ P.corrupt
/-- The parties of a list open their runs. -/
def waits (τ : P.Terms) (runs : P.H → P.Id) (l : List P.H) : D.Network Unit := l.forM fun j => post D (.wait (runs j) j τ)
/-- All honest holders open their runs, and the dealer deals. -/
def offer (τ : P.Terms) (runs : P.H → P.Id) : D.Network (Option (P.Dg × (Dealt P → Option P.K))) := do
  waits D τ runs (honestOf τ).toList
  post D (.deal τ runs)
/-- The state after these runs have been opened. -/
def waitedAll (τ : P.Terms) (runs : P.H → P.Id) (l : List P.H) (s : St P) : St P := l.foldl (fun s j => waited (runs j) j τ s) s
/-- The state after the deal. -/
def offered (τ : P.Terms) (runs : P.H → P.Id) (a : Lot P) (s : St P) : St P := after τ runs a (waitedAll τ runs (honestOf τ).toList s)

theorem on_waits (τ runs l) (f : Unit → D.Network α) :
    lawWith (under g (asking D)) (waits D τ runs l >>= f) (s, t) = lawWith (under g (asking D)) (f ()) (waitedAll τ runs l s, t) := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih => exact ((congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)).trans ih

theorem waitedAll_facts {τ : P.Terms} {runs : P.H → P.Id} (inj : Injective runs) {l : List P.H} (nd : l.Nodup)
    (a : ∀ j ∈ l, j ∈ honestOf τ ∧ s.2 (runs j) = .unused) : (waitedAll τ runs l s).1 = s.1 ∧
    (∀ j ∈ l, (waitedAll τ runs l s).2 (runs j) = .waiting j τ) ∧ ∀ m, (∀ j ∈ l, runs j ≠ m) → (waitedAll τ runs l s).2 m = s.2 m := by
  induction l generalizing s with
  | nil => exact ⟨rfl, nofun, fun _ _ => rfl⟩
  | cons j l ih =>
    obtain ⟨b, c⟩ := a j (List.mem_cons_self ..)
    have nj := (List.nodup_cons.1 nd).1
    have ne {i} (hi : i ∈ l) : runs i ≠ runs j := fun k => nj (inj k ▸ hi)
    have e : waited (runs j) j τ s = (s.1, update s.2 (runs j) (.waiting j τ)) := if_pos ⟨c, (mem_sdiff.1 b).2, (mem_sdiff.1 b).1⟩
    obtain ⟨u, v, w⟩ := ih (s := (s.1, update s.2 (runs j) (.waiting j τ))) (List.nodup_cons.1 nd).2 fun i hi =>
      ⟨(a i (List.mem_cons_of_mem _ hi)).1, (update_of_ne (ne hi) ..).trans (a i (List.mem_cons_of_mem _ hi)).2⟩
    rw [waitedAll, List.foldl_cons, e]
    refine ⟨u, fun i hi => ?_, fun m hm => (w m fun i hi => hm i (List.mem_cons_of_mem _ hi)).trans
      (update_of_ne (hm j (List.mem_cons_self ..)).symm ..)⟩
    rcases List.mem_cons.1 hi with rfl | hi
    exacts [(w _ fun _ => ne).trans (update_self _ _ s.2), v i hi]

variable {τ : P.Terms} {runs : P.H → P.Id} (inj : Injective runs) (free : ∀ j ∈ honestOf τ, s.2 (runs j) = .unused)
include inj free
theorem on_offer (f : _ → D.Network α) : lawWith (under g (asking D)) (offer D τ runs >>= f) (s, t) =
    (g (.inl (s.1, τ)) t).bind fun r => lawWith (under g (asking D)) (f (shownOf τ r.1)) (offered τ runs r.1 s, r.2) := by
  obtain ⟨u, v, -⟩ := waitedAll_facts inj (nodup_toList (honestOf τ)) fun j hj => ⟨mem_toList.1 hj, free j (mem_toList.1 hj)⟩
  rw [offer, LawfulMonad.bind_assoc, on_waits, Prog.ask_seq, lawWith]
  simp only [under, desk, posts_deal D _ _ fun j hj => v j (mem_toList.2 hj), lawWith_map, lawWith, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rw [u]; rfl
theorem offered_sent (a : Lot P) {j} (hj : j ∈ honestOf τ) : (offered τ runs a s).2 (runs j) = .sent ⟨j, τ, a.1⟩ a.2 := by
  have e : ∃ i ∈ honestOf τ, runs i = runs j := ⟨j, hj, rfl⟩
  exact (dif_pos e).trans (by rw [inj e.choose_spec.2])
theorem offered_other (a : Lot P) {m} (h : ∀ j ∈ honestOf τ, runs j ≠ m) : (offered τ runs a s).2 m = s.2 m :=
  (dif_neg fun ⟨j, b, c⟩ => h j b c).trans ((waitedAll_facts inj (nodup_toList (honestOf τ))
    fun j hj => ⟨mem_toList.1 hj, free j (mem_toList.1 hj)⟩).2.2 m fun j hj => h j (mem_toList.1 hj))
omit inj free

theorem on_take {m h k} (e : s.2 m = .sent h k) (n : ¬ Taken s h) (f : Prop → D.Network α) :
    lawWith (under g (asking D)) (post D (.take m) >>= f) (s, t) =
      lawWith (under g (asking D)) (f True) ((s.1, update s.2 m (.stored h k)), t) := by
  rw [Prog.ask_seq, lawWith]
  simp only [under, desk, posts_take D _ _ e n, lawWith_pure, PMF.pure_map, PMF.pure_bind]; rfl
theorem on_look (c : P.Look) (f : c.Ans → D.Network α) :
    lawWith (under g (asking D)) (.ask (.inr c) .ret >>= f) (s, t) = lawWith (under g (asking D)) (f (shows D s.2 c)) (s, t) :=
  (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)
theorem on_hash (z : D.Hash) (f : Hash.Ans D z → D.Network α) : lawWith (under g (asking D)) (post D (.hash z) >>= f) (s, t) =
    (g (.inr z) t).bind fun r => lawWith (under g (asking D)) (f r.1) (s, r.2) := by
  rw [Prog.ask_seq, lawWith]
  simp only [under, desk, posts, lawWith_map, lawWith, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl
theorem chance_opened (A : D.Network Prop) : chance g (opened D A) t = chance (under g (asking D)) A ((0, fun _ => .unused), t) := by
  rw [chance, opened, mean_lawWith_map, mean_lawWith_serve]; rfl
end Steps

theorem waits_calls (τ runs l) {o : D.Post ⊕ P.Look → Bool} (h : ∀ m i τ, o (.inl (.wait m i τ)) = false) : (waits D τ runs l).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons j l ih => exact ⟨by simp [h], fun _ => ih.mono zero_le⟩

end SeedEngine.Specified.Witness.Deal
