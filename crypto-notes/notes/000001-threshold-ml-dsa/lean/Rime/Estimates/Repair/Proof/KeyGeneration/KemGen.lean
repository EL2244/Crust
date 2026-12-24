import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.On
import Common.Tools.Prog
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Kem
open Classical Function Shared.GamesRime Common
open scoped ENNReal
variable {I Q α β γ Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

def Cpl (p : PMF α) (p' : PMF β) (Rel : α → β → Prop) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, Rel a b → F a ≤ F' b) → avg p F ≤ avg p' F'
theorem abind (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind p f φ
theorem Cpl.pure {a : α} {b : β} {Rel : α → β → Prop} (h : Rel a b) : Cpl (.pure a) (.pure b) Rel :=
  fun F F' u => by rw [avg_pure, avg_pure]; exact u _ _ h
theorem Cpl.bind {δ : Type} {p : PMF α} {p' : PMF β} {f : α → PMF γ} {f' : β → PMF δ} {S : α → β → Prop} {Rel : γ → δ → Prop}
    (h : Cpl p p' S) (h' : ∀ a b, S a b → Cpl (f a) (f' b) Rel) : Cpl (p.bind f) (p'.bind f') Rel :=
  fun F F' u => by rw [abind, abind]; exact h _ _ fun a b s => h' a b s F F' u
theorem Cpl.refl (p : PMF α) : Cpl p p Eq := fun _ _ u => avg_le_avg fun a _ => u a a rfl
theorem Cpl.same (p : PMF α) {f : α → PMF γ} {f' : α → PMF β} {Rel : γ → β → Prop} (h : ∀ a, Cpl (f a) (f' a) Rel) :
    Cpl (p.bind f) (p.bind f') Rel := (Cpl.refl p).bind fun a _ e => e ▸ h a
theorem Cpl.mono {p : PMF α} {p' : PMF β} {S Rel : α → β → Prop} (h : Cpl p p' S) (u : ∀ a b, S a b → Rel a b) : Cpl p p' Rel :=
  fun F F' w => h F F' fun a b s => w a b (u a b s)
theorem Cpl.map {δ : Type} {p : PMF α} {p' : PMF β} {f : α → γ} {f' : β → δ} {Rel : γ → δ → Prop}
    (h : Cpl p p' fun a b => Rel (f a) (f' b)) : Cpl (p.map f) (p'.map f') Rel :=
  fun F F' u => by rw [avg_map, avg_map]; exact h _ _ fun a b s => u _ _ s
theorem Cpl.left {p : PMF α} {p' : PMF β} {S : α → β → Prop} (h : Cpl p p' S) {P : α → Prop} (u : ∀ a ∈ p.support, P a) :
    Cpl p p' fun a b => S a b ∧ P a := fun F F' w =>
  (avg_le_avg (F' := fun a => if P a then F a else 0) fun a ha => by simp [u a ha]).trans
    (h _ _ fun a b s => by split_ifs with c; exacts [w a b ⟨s, c⟩, zero_le])
theorem Cpl.all (p : PMF α) (p' : PMF β) {Rel : α → β → Prop} (h : ∀ a ∈ p.support, ∀ b, Rel a b) : Cpl p p' Rel := fun F _ u =>
  (avg_le_avg fun a ha => (avg_const p' (F a)).symm.le.trans (avg_le_avg fun b _ => u a b (h a ha b))).trans (avg_const ..).le

theorem on_tab {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool}
    (Rel : σ → Tab V → τ → Tab V' → Prop)
    (first : Cpl (lazyT ν f fun _ => none) (lazyT ν' f' fun _ => none) fun a b => a.1.1 = b.1.1 ∧ Rel a.1.2 a.2 b.1.2 b.2)
    (step : ∀ x s T t T', Rel s T t T' → Cpl (lazyT ν (h x s) T) (lazyT ν' (h' x t) T')
      fun a b => a.1.1 = b.1.1 ∧ Rel a.1.2 a.2 b.1.2 b.2)
    (last : ∀ a s T t T', Rel s T t T' → lazy ν (l a s) T true ≤ lazy ν' (l' a t) T' true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν' f' h' l').chance A := by
  refine chance_le _ _ (fun s t => Rel s.1 s.2 t.1 t.2) (fun F F' u => ?_) (fun x s t F F' r u => ?_) (fun a s t r => ?_) A
  · simp only [Game.on, raise_lower]
    exact first _ _ fun a b c => c.1 ▸ u _ _ _ c.2
  · simp only [Game.law, Game.on, raise_lower]
    refine Cpl.map (Rel := fun a b => a.1 = b.1 ∧ Rel a.2.1 a.2.2 b.2.1 b.2.2) (step x _ _ _ _ r) _ _ ?_
    rintro ⟨a, s'⟩ ⟨b, t'⟩ ⟨rfl, c⟩; exact u _ _ _ c
  · simp only [Game.fin, Game.on, raise_lower]; exact last a _ _ _ _ r

def Off (S : Z → Prop) (T T' : Tab V) : Prop := ∀ z, ¬ S z → T z = T' z
def Avoids (S : Z → Prop) (p : Prog Z V α) : Prop := Law.Calls (fun z => decide (S z)) p 0
theorem off {ν : (z : Z) → PMF (V z)} {S : Z → Prop} {p : Prog Z V α} (h : Avoids S p) {T T' : Tab V} (u : Off S T T') :
    Cpl (lazyT ν p T) (lazyT ν p T') fun a b => a.1 = b.1 ∧ Off S a.2 b.2 ∧ ∀ z, S z → a.2 z = T z ∧ b.2 z = T' z := by
  induction p generalizing T T' with
  | ret a => exact .pure ⟨rfl, u, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw p k ih =>
    exact ((Cpl.refl p).left (P := (· ∈ p.support)) fun _ => id).bind fun a b e => e.1 ▸ ih a (h a e.2) u
  | ask z k ih =>
    have n : ¬ S z := fun c => by have := h.1; simp [c] at this
    have h' (v) : Avoids S (k v) := by have := h.2 v; rwa [Nat.zero_sub] at this
    cases e : T z with
    | some v => rw [lazyT_ask_some k e, lazyT_ask_some k ((u z n).symm.trans e)]; exact ih v (h' v) u
    | none =>
      rw [lazyT_ask_none k e, lazyT_ask_none k ((u z n).symm.trans e)]
      refine .same _ fun v => (ih v (h' v) (T := update T z (some v)) (T' := update T' z (some v)) fun y c => ?_).mono
        fun a b w => ⟨w.1, w.2.1, fun y c => ?_⟩
      · by_cases q : y = z
        · subst q; simp
        · simp [update_of_ne q, u y c]
      · have q : y ≠ z := fun q => n (q ▸ c)
        simpa [update_of_ne q] using w.2.2 y c
theorem off_last {ν : (z : Z) → PMF (V z)} {S : Z → Prop} {p : Prog Z V Bool} (h : Avoids S p) {T T' : Tab V} (u : Off S T T') :
    lazy ν p T true ≤ lazy ν p T' true := by
  rw [lazy_eq_map, lazy_eq_map, ← avg_true, ← avg_true, avg_map, avg_map]
  exact off h u _ _ fun a b c => by simp [c.1]
theorem via_call (p : Prog Z V α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem via_via {Z'' : Type} {V'' : Z'' → Type} (r : (z : Z) → Prog Z' V' (V z)) (r' : (z : Z') → Prog Z'' V'' (V' z)) (p : Prog Z V α) :
    (p.via r).via r' = p.via fun z => (r z).via r' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (Hop.via_bind r' (r z) _).trans (congrArg _ (funext ih))
theorem avoids_via {S : Z' → Prop} {r : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, Avoids S (r z)) (p : Prog Z V α) : Avoids S (p.via r) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask z k ih => exact calls_add (m := 0) (h z) ih
def blank (S : Z → Prop) (d : (z : Z) → V z) (z : Z) : Prog Z V (V z) := if S z then pure (d z) else call z
theorem avoids_of_blank {S : Z → Prop} {d : (z : Z) → V z} {p : Prog Z V α} (h : p.via call = p.via (blank S d)) : Avoids S p := by
  rw [← via_call p, h]
  refine avoids_via (fun z => ?_) p
  unfold blank; split_ifs with c
  · trivial
  · exact calls_call z (by simp [c])
theorem fixed_via (g : (z : Z') → V' z) (g' : (z : Z) → V z) {r : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, fixed g (r z) = .pure (g' z))
    (p : Prog Z V α) : fixed g (p.via r) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)

section
variable {Y ι : Type} (ν : (z : Z) → PMF (V z))
theorem lazy_mixed (N : (z : Z) → V z → V z) (p : Prog Z V α) (z₀ : Z) (id' : ∀ z ≠ z₀, ∀ v, N z v = v) {T T' : Tab V} {w : V z₀}
    (h : T' z₀ = some w) (h' : T z₀ = some (N z₀ w)) (u : ∀ z ≠ z₀, T z = T' z) :
    lazy ν (p.via fun z => N z <$> call z) T' = lazy ν p T := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b h h' u)
  | ask z k ih =>
    change lazy ν (.ask z fun v => (k (N z v)).via _) T' = _
    by_cases c : z = z₀
    · subst c; rw [lazy_ask_some _ h, lazy_ask_some _ h']; exact ih _ h h' u
    · cases e : T z with
      | some v => rw [lazy_ask_some _ e, lazy_ask_some _ ((u z c).symm.trans e), id' z c]; exact ih _ h h' u
      | none =>
        rw [lazy_ask_none _ e, lazy_ask_none _ ((u z c).symm.trans e)]
        refine congrArg _ (funext fun v => ?_)
        rw [id' z c]
        refine ih _ (by rw [update_of_ne (Ne.symm c), h]) (by rw [update_of_ne (Ne.symm c), h']) fun y hy => ?_
        by_cases q : y = z
        · subst q; simp
        · simp [update_of_ne q, u y hy]
theorem mix_one (μ : PMF Y) (N : Y → (z : Z) → V z → V z) (z₀ : Z) (id' : ∀ y, ∀ z ≠ z₀, ∀ v, N y z v = v)
    (law : (μ.bind fun y => (ν z₀).map (N y z₀)) = ν z₀) (p : Prog Z V α) :
    (μ.bind fun y => lazy ν (p.via fun z => N y z <$> call z) fun _ => none) = lazy ν p fun _ => none := by
  rw [← fill p (z := z₀) rfl]
  conv_rhs => rw [← law]
  rw [PMF.bind_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [← fill (z := z₀) _ rfl, PMF.bind_map]
  exact congrArg _ (funext fun w => lazy_mixed ν (N y) p z₀ (id' y) (update_self ..) (update_self ..)
    fun z c => by simp [update_of_ne c])
variable [Fintype ι] [Fintype Y] [Nonempty Y]
theorem mix (idx : Z → Option ι) (N : Y → (z : Z) → V z → V z) (inj : ∀ z z' i, idx z = some i → idx z' = some i → z = z')
    (law : ∀ z i, idx z = some i → ((unif Y).bind fun y => (ν z).map (N y z)) = ν z) (p : Prog Z V α) :
    ((unif (ι → Y)).bind fun x => lazy ν (p.via fun z => (fun v => (idx z).elim v fun i => N (x i) z v) <$> call z) fun _ => none) =
      lazy ν p fun _ => none := by
  let M (s : Finset ι) (x : ι → Y) (z : Z) (v : V z) : V z := (idx z).elim v fun i => if i ∈ s then N (x i) z v else v
  have key (s : Finset ι) : ((unif (ι → Y)).bind fun x => lazy ν (p.via fun z => M s x z <$> call z) fun _ => none) =
      lazy ν p fun _ => none := by
    induction s using Finset.induction_on with
    | empty =>
      have e0 (x : ι → Y) : (fun z => M ∅ x z <$> call z) = (call : (z : Z) → Prog Z V (V z)) := funext fun z => by
        have : M ∅ x z = id := funext fun v => by unfold M; cases idx z <;> simp
        rw [this]; rfl
      simp only [e0, via_call, PMF.bind_const]
    | insert i s hi ih =>
      by_cases c : ∃ z₀, idx z₀ = some i
      · obtain ⟨z₀, c⟩ := c
        rw [← ih]
        ext a
        have e := Key.avg_redraw (N := Y) i fun x => lazy ν (p.via fun z => M (insert i s) x z <$> call z) (fun _ => none) a
        rw [Key.avg_comm] at e
        refine Eq.trans (PMF.bind_apply ..) (e.trans (tsum_congr fun x => congrArg _ ?_))
        beta_reduce
        rw [← mix_one ν (unif Y) (p := p.via fun z => M s x z <$> call z) (fun y z v => if idx z = some i then N y z v else v) z₀
          (fun y z hz v => if_neg fun q => hz (inj _ _ _ q c)) (by simpa [c] using law z₀ i c)]
        refine tsum_congr fun y => congrArg _ ?_
        beta_reduce
        rw [via_via]
        congr 3
        funext z
        change Prog.ask z _ = Prog.ask z _
        congr 1; funext v
        change Prog.ret _ = Prog.ret _
        congr 1; unfold M
        cases q : idx z with
        | none => simp
        | some j => by_cases w : j = i
                    · subst w; simp [hi]
                    · simp [w, update_of_ne w]
      · rw [← ih]; congr 1; funext x; congr 2; funext z; congr 1; funext v; unfold M
        cases q : idx z with
        | none => rfl
        | some j => have : j ≠ i := fun w => c ⟨z, w ▸ q⟩
                    simp [this]
  simpa [M] using key Finset.univ
end
theorem on_drawn {X : Type} (ν : (z : Z) → PMF (V z)) (μ : PMF X) (f : X → Prog Z V (I × σ))
    (h : X → (x : Q) → σ → Prog Z V (R x × σ)) (l : X → α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    lazy ν (play (sample μ >>= fun k => (fun r => (r.1, r.2, k)) <$> f k)
      (fun x s => (fun r => (r.1, r.2, s.2)) <$> h s.2 x s.1) (fun a s => l s.2 a s.1) A) (fun _ => none) =
    μ.bind fun k => lazy ν (play (f k) (h k) (l k) A) fun _ => none := by
  have e (k) (p : Prog Q R α) (s) : p.serve (fun x (s : σ × X) => (fun r => (r.1, r.2, s.2)) <$> h s.2 x s.1) (s, k) =
      (fun r => (r.1, r.2, k)) <$> p.serve (h k) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw p f ih => exact congrArg _ (funext fun b => ih b s)
    | ask x f ih =>
      change (_ <$> h k x s) >>= _ = _ <$> (h k x s >>= _)
      rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih _ _)
  unfold play
  rw [LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun k => congrArg (lazy ν · _) ?_)
  change (_ <$> f k) >>= _ = _
  rw [bind_map_left]
  exact congrArg _ (funext fun y => by rw [e, bind_map_left])
end Rime.Estimates.Repair.Still.Keygen.Kem
