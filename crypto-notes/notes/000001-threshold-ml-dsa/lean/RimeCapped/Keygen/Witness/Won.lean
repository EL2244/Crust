import RimeCapped.Keygen.Witness.Claims
import Common.Hops.Proof.LawPlay
import Common.Hops.Proof.LawVia
import Rime.Witness.Live.KeyWin
/-! # The game can be won when identity keys fail -/
noncomputable section
namespace RimeCapped.Keygen.Wit
open Classical Finset Function Common Common.Hop
open Rime.Live (ev ev_pure ev_bind ev_map ev_call ev_pointOf)
theorem ev_mem_lazy {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) :
    ∀ T : (z : Z) → Option (V z), (∀ z v, T z = some v → v = g z) → ev g p ∈ (lazy ν p T).support := by
  induction p with
  | ret b => exact fun _ _ => (PMF.mem_support_pure_iff _ _).2 rfl
  | draw l k ih => exact fun T hT => (PMF.mem_support_bind_iff _ _ _).2 ⟨_, l.support_nonempty.some_mem, ih _ T hT⟩
  | ask z k ih =>
    intro T hT
    rcases e : T z with _ | v <;> simp only [lazy, e]
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hg z, ih _ _ fun y u hy => ?_⟩
      by_cases c : y = z
      · subst c; rw [update_self] at hy; cases hy; rfl
      · rw [update_of_ne c] at hy; exact hT _ _ hy
    · cases hT _ _ e; exact ih _ T hT
theorem ev_each {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ (n : ℕ) (f : Fin n → Prog Z V α), ev g (each n f) = fun i => ev g (f i)
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    simp only [each, ev_bind, ev_pure, ev_each g n]
    funext i; cases i using Fin.cases <;> rfl
variable {G : Setting} {T : Signer G} {α β : Type} (g : (z : Ora T) → z.Ans)
def val (p : Y T α) : Option α := ev g p.run
@[simp] theorem val_pure (a : α) : val g (pure a : Y T α) = some a := rfl
@[simp] theorem val_bind (p : Y T α) (f : α → Y T β) : val g (p >>= f) = (val g p).bind fun a => val g (f a) := by
  refine (ev_bind g p.run _).trans ?_
  unfold val; cases ev g p.run <;> rfl
@[simp] theorem val_H (x : Point G) : val (α := no_index x.Ans) g (H x) = some (g (.h x)) := rfl
@[simp] theorem val_expand (r : Key) : val g (expandA r) = some (g (.a r)) := rfl
theorem val_test (p : Prop) (h : p) : val g (test p : Y T Unit) = some () := by unfold test; rw [if_pos h]; rfl
theorem val_all {ι : Type} (l : List ι) (f : ι → Y T Unit) (h : ∀ a, val g (f a) = some ()) : val g (all l f) = some () := by
  induction l with
  | nil => rfl
  | cons a l ih => have : all (a :: l) f = f a >>= fun _ => all l f := rfl
                   rw [this, val_bind, h]; exact ih

def vkOf (seed : Party G → Key) : Party G → Option G.W.identity.VK := fun j =>
  if Honest j then some (G.W.identity.gen (g (.h (.identity (seed j))))).1 else none
theorem first_ev (c : Win T) : ∃ seed, ev (Z := Ora T) g (raise ((game T c).first ())) =
    (vkOf g seed, (⟨seed, vkOf g seed, none, [], [], [], fun _ => T.empty⟩ : State T)) := by
  refine ⟨ev g (sample (unif (Party G → Key))), (congrArg (ev g) (raise_lower _)).trans ((ev_bind g _ _).trans ((ev_bind g _ _).trans ?_))⟩
  rw [ev_each]
  have e (seed : Party G → Key) : (fun i => Option.map (fun x => (G.W.identity.gen x).1)
      (ev g (if Honest i then (H (T := T) (.identity (seed i))).run else pure none))) = vkOf g seed := funext fun i => by
    unfold vkOf; split <;> rfl
  exact congrArg (fun v => (v, (⟨_, v, none, [], [], [], fun _ => T.empty⟩ : State T))) (e _)
theorem one_move (c : Win T) (p : (Party G → Option G.W.identity.VK) → Description G) (f : Forgery G)
    (h : ∀ seed, Injective (p (vkOf g seed)).keys ∧ ∀ i, Honest i → vkOf g seed i = some ((p (vkOf g seed)).keys i))
    (h' : ∀ p, ∃ G', val g (check p f.recoveryData) = some G' ∧
      ev g (verdict T c (fun y => call (Ora.f y)) G'.pk (fun _ => T.empty) f.ctx f.msg f.sig) = true) :
    ev (Z := Ora T) g ((game T c).play fun vk => .ask (.name (p vk)) fun _ => .ret f) = true := by
  obtain ⟨seed, e⟩ := first_ev g c
  refine (ev_bind g _ _).trans ?_
  erw [e]
  refine (ev_bind g _ _).trans ?_
  have n : ev (Z := Ora T) g (Prog.serve (fun x s => raise ((game T c).host x s)) (.ask (.name (p (vkOf g seed))) fun _ => .ret f)
      (⟨seed, vkOf g seed, none, [], [], [], fun _ => T.empty⟩ : State T)) =
      (f, (⟨seed, vkOf g seed, some (p (vkOf g seed)), [], [], [], fun _ => T.empty⟩ : State T)) := by
    refine (ev_bind g _ _).trans ?_
    refine congrArg (fun x : State T => (f, x)) ?_
    refine (congrArg (fun q : X T (Unit × State T) => (ev g q).2) (raise_lower (answer (.name (p (vkOf g seed))) _))).trans ?_
    rw [answer, if_pos ⟨rfl, by simp, h seed⟩]; rfl
  refine (congrArg (fun r : Forgery G × State T => ev (Z := Ora T) g (raise ((game T c).last r.1 r.2))) n).trans ?_
  obtain ⟨G', e1, e2⟩ := h' (p (vkOf g seed))
  refine (congrArg (ev g) (raise_lower _)).trans ((ev_bind g _ _).trans ?_)
  rw [show ev g (check _ _).run = some G' from e1]; exact e2
variable {ρ : Row} (S : Samplers ρ) (D : Draws ρ) (i : Fin ρ.T) (K : Kem) (F : Prf) (a b : ℕ)
def world : World ρ.T := ⟨univ.erase i, i, loose, K, F, a, b⟩
def data : RecoveryData (setting S (world i K F a b)) :=
  ⟨0, ⟨0, 0, fun j => (0, List.replicate (above j).length 0, none), 0⟩, fun j => ((List.replicate (secretSize j) 0, 0), ())⟩
def names (vk : Fin ρ.T → Option (Key ⊕ ℕ)) : Description (setting S (world i K F a b)) := ⟨[], fun j => (vk j).getD (.inr j)⟩
def forger : Attacker (signer S (world i K F a b) D) := fun vk => .ask (.name (names S i K F a b vk)) fun _ => .ret ⟨data S i K F a b, [], [], Rime.Live.forged 0⟩
def table : (z : Ora (signer S (world i K F a b) D)) → z.Ans
  | .f _ => 0
  | z => z.law.support_nonempty.some
theorem table_mem (z) : table S D i K F a b z ∈ (Ora.law z).support := by
  cases z
  case f => exact PMF.mem_support_uniformOfFintype _
  all_goals exact Set.Nonempty.some_mem _
theorem check_ok (g : (z : Ora (signer S (world i K F a b) D)) → z.Ans) (p) : ∃ G', val g (check p (data S i K F a b)) = some G' := by
  rw [check, val_bind, val_test _ _ (by intro j; simp [data, Listed])]
  simp only [Option.bind_some, val_bind, val_H]
  rw [val_all _ _ _ fun j => by simp only [val_bind, val_H, Option.bind_some]; exact val_test _ _ rfl]
  exact ⟨_, rfl⟩
theorem won_at (w) : 0 < (game _ (winAt S (world i K F a b) D w i)).chance (forger S D i K F a b) := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  have m := ev_mem_lazy (table_mem S D i K F a b) ((game _ (winAt S (world i K F a b) D w i)).play (forger S D i K F a b)) (fun _ => none) (by simp)
  suffices e : ev (table S D i K F a b) ((game _ (winAt S (world i K F a b) D w i)).play (forger S D i K F a b)) = true from e ▸ m
  refine one_move (G := setting S (world i K F a b)) (T := signer S (world i K F a b) D) (table S D i K F a b) _ (names S i K F a b) _ (fun seed => ?_) fun p => ?_
  · have hv (j : Fin ρ.T) (c : j ≠ i) : vkOf (table S D i K F a b) seed j = none := if_neg (by simp [Honest, world, c])
    have hi : vkOf (table S D i K F a b) seed i = some (.inl (table S D i K F a b (.h (.identity (seed i))))) := if_pos (by simp [Honest, world])
    refine ⟨fun j l e => ?_, fun j h => ?_⟩
    · by_cases c : j = i <;> by_cases d : l = i
      · rw [c, d]
      · rw [c] at e; simp only [names, hi, hv l d] at e; cases e
      · rw [d] at e; simp only [names, hi, hv j c] at e; cases e
      · simp only [names, hv l d, hv j c] at e; exact Fin.ext (Sum.inr.inj e)
    · have c : j = i := by simpa [Honest, world] using h
      rw [c]; simp only [names, hi]; rfl
  · obtain ⟨G', e⟩ := check_ok S D i K F a b (table S D i K F a b) p
    refine ⟨G', e, ?_⟩
    obtain ⟨x, hx⟩ := ev_pointOf (table S D i K F a b) (hash := fun y => call (Ora.f y)) (o := 0) (fun _ => rfl) G'.pk (format [] [])
    simp only [verdict, ev_bind, ev_pure, hx]
    cases w <;> simp [winAt]
theorem won : Won := fun _ S D i K F a b => ⟨forger S D i K F a b, ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, won_at S D i K F a b⟩
end RimeCapped.Keygen.Wit

