import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.LawSim
import MoulinHelped.Proof.Fast.KeySplit
open Common.Hop
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

theorem pot_init (g : Oracles) (R : ℕ) : Upst.pot (G := G) (World.empty, GameState.init.2, false) g R = R * (3 / 2 ^ 148) := by
  have nf : ∀ m, ¬ Upst.Fooled (G := G) (World.empty, GameState.init.2, false) g m := fun m ⟨no, I, v, d, h, _⟩ => by
    simp [World.empty] at h
  have nl : ∀ m, ¬ Upst.Listed (G := G) (World.empty, GameState.init.2, false) m := fun m ⟨no, I, v, h, _⟩ => by
    simp [World.empty] at h
  simp [Upst.pot, nf, nl]

theorem keyNo_lt_makes {z : Upst G} {no : ℕ} {I : SessionId G} {v : Party G → OutputShares} (h : z.1.committed[no]? = some (I, v))
    (hm : I.1 matches .keygen _) : z.keyNo no < z.makes := by
  obtain ⟨hno, heq⟩ := List.getElem?_eq_some_iff.1 h
  have split : z.makes = z.keyNo no + ((z.1.committed.drop no).countP fun y => y.1.1 matches .keygen _) := by
    rw [Upst.makes, Upst.keyNo, List.countP_map]
    conv_lhs => rw [← List.take_append_drop no z.1.committed]
    rw [List.countP_append]; rfl
  rw [split, List.drop_eq_getElem_cons hno, List.countP_cons, heq]
  simp only [hm, if_true]
  omega

theorem plant_congr (z : Upst G) {n n' : ℕ → Omega} (h : ∀ k < z.makes, n k = n' k) : z.plant n = z.plant n' := by
  have hs : ∀ no, z.shift n no = z.shift n' no := by
    intro no; funext j
    rcases e : z.1.committed[no]? with _ | ⟨I, v⟩
    · simp only [Upst.shift, e]
    · rcases hI : I.1 with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
      · simp only [Upst.shift, e, hI]; rw [h _ (keyNo_lt_makes e (by rw [hI]))]
      · simp only [Upst.shift, e, hI]
      · simp only [Upst.shift, e, hI]
  simp only [Upst.plant, hs]

theorem redraw_eq (z' : Upst G) (m : ℕ) (hz : m < G.maxKeys ∨ z'.makes ≤ m)
    (F : Upst G → ℝ≥0∞) :
    avg (unif (Fin G.maxKeys → Omega)) (fun n => avg (unif Omega) fun ω =>
      F (z'.plant (update (fun k => if h : k < G.maxKeys then n ⟨k, h⟩ else 0) m ω))) =
    avg (unif (Fin G.maxKeys → Omega)) fun n => F (z'.fam G.maxKeys n) := by
  rcases hz with hm | hm
  · have e : ∀ (n : Fin G.maxKeys → Omega) ω, update (fun k => if h : k < G.maxKeys then n ⟨k, h⟩ else 0) m ω =
        fun k => if h : k < G.maxKeys then update n ⟨m, hm⟩ ω ⟨k, h⟩ else 0 := by
      intro n ω; funext k
      by_cases hk : k = m
      · subst hk; simp [hm]
      · rw [update_of_ne hk]
        split_ifs with h'
        · rw [update_of_ne fun e => hk (congrArg Fin.val e)]
        · rfl
    simp only [e]
    rw [Key.avg_comm]
    have e2 := congrArg (avg · fun n => F (z'.fam G.maxKeys n)) (Reprogram.unif_update (Y := Omega) (⟨m, hm⟩ : Fin G.maxKeys) PMF.pure)
    simp only [Key.avg_bind', avg_pure] at e2
    exact e2
  · have e : ∀ (n : Fin G.maxKeys → Omega) ω, z'.plant (update (fun k => if h : k < G.maxKeys then n ⟨k, h⟩ else 0) m ω) =
        z'.fam G.maxKeys n := fun n ω => plant_congr z' fun k hk => by rw [update_of_ne (by omega)]
    simp only [e, Key.avg_const]

theorem mixedDead {Q α σ τ N : Type} {R : Q → Type} (μ : PMF N) {h : (x : Q) → σ → PMF (R x × σ)}
    {fin : α → σ → ℝ≥0∞} (Dead : σ → Prop) (dfin : ∀ a s, Dead s → fin a s = 0)
    (dstep : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (κ : τ → N → σ) (Inv : τ → Prop) (Φ : τ → ℝ≥0∞)
    (last : ∀ a t, Inv t → avg μ (fun n => fin a (κ t n)) ≤ Φ t)
    (step : ∀ x t (F : R x × σ → ℝ≥0∞), Inv t → (∀ r, Dead r.2 → F r = 0) →
      (∀ a t', Inv t' → avg μ (fun n => F (a, κ t' n)) ≤ Φ t') → avg μ (fun n => avg (h x (κ t n)) F) ≤ Φ t)
    (p : Prog Q R α) : ∀ t, Inv t → avg μ (fun n => Hop.val h fin p (κ t n)) ≤ Φ t := by
  have zero : ∀ (p : Prog Q R α) s, Dead s → Hop.val h fin p s = 0 := by
    intro p
    induction p with
    | ret a => intro s d; simp only [val_ret]; exact dfin a s d
    | draw q k ih =>
      intro s d; simp only [val_draw]
      rw [show (fun b => Hop.val h fin (k b) s) = fun _ => 0 from funext fun b => ih b s d, Key.avg_const]
    | ask x k ih =>
      intro s d; simp only [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (dstep x s d r hr)).le).trans_eq (Key.avg_const _ _)) zero_le
  induction p with
  | ret a => intro t i; simp only [val_ret]; exact last a t i
  | draw q k ih =>
    intro t i; simp only [val_draw]; rw [Key.avg_comm]
    exact (avg_le_avg fun b _ => ih b t i).trans_eq (Key.avg_const _ _)
  | ask x k ih =>
    intro t i; simp only [val_ask]
    exact step x t _ i (fun r d => zero _ r.2 d) fun a t' i' => ih a t' i'

theorem famJoin : FamJoin := fun plan G g A ok h => by
  obtain ⟨lost, Inv, init, below, last, keeps, reveal⟩ := plan G g ok h
  have := mixedDead (unif (Fin G.maxKeys → Omega)) (h := upStep g)
    (fin := fun a z => payOn g (fun s => s.BrokenAt g ∧ ¬ s.Split) a z.2) (fun z => z.2.2 = true)
    (fun a z d => by simp [payOn, d]) (fun x z d r hr => lost x z d r hr) (fun z n => z.fam G.maxKeys n) Inv
    (fun z => z.pot g G.maxKeys) ?last ?step (A ()) _ init
  · have e : ∀ n, Upst.fam (G := G) (World.empty, GameState.init.2, false) G.maxKeys n = (World.empty, GameState.init.2, false) :=
      fun _ => rfl
    simp only [e, Key.avg_const] at this
    exact this.trans_eq (pot_init g G.maxKeys)
  case last =>
    intro a z hz
    rw [show (fun n => payOn g (fun s => s.BrokenAt g ∧ ¬ s.Split) a (z.fam G.maxKeys n).2) =
      fun _ => payOn g (fun s => s.BrokenAt g ∧ ¬ s.Split) a z.2 from
        funext fun n => by
          have e1 : (z.fam G.maxKeys n).2.2 = z.2.2 := rfl
          have e2 : (z.fam G.maxKeys n).2.1.BrokenAt g ↔ z.2.1.BrokenAt g := Iff.rfl
          have e3 : (z.fam G.maxKeys n).2.1.Split ↔ z.2.1.Split := Fast.Key.split_plant z _
          simp only [payOn, e1, e2, e3]
          split_ifs <;> rfl, Key.avg_const]
    unfold payOn
    split_ifs with h1 h2
    · exact zero_le
    · obtain ⟨m, hm⟩ := last z hz ⟨h1, h2.1, h2.2⟩
      rw [Upst.pot, if_pos ⟨m, hm⟩]
      exact le_self_add
    · exact zero_le
  case step =>
    intro x z F hz hv hF
    have hv' : ∀ a (y : Upst G), y.2.2 = true → F (a, y) = 0 := fun a y d => hv (a, y) d
    by_cases hr : Reveals g x z
    · exact reveal x z F hz hr hv' hF
    obtain ⟨eq, sup⟩ := keeps x z hz hr
    have eq' : ∀ n, avg (upStep g x (z.fam G.maxKeys n)) F = avg (upStep0 g x z) fun r => avg (unif Omega) fun ω =>
        F (r.1, r.2.plant (update (fun k => if h : k < G.maxKeys then n ⟨k, h⟩ else 0) z.makes ω)) := fun n => eq _ F hv'
    simp only [eq']
    rw [Key.avg_comm]
    calc avg (upStep0 g x z) (fun r => avg (unif (Fin G.maxKeys → Omega)) fun n => avg (unif Omega) fun ω =>
          F (r.1, r.2.plant (update (fun k => if h : k < G.maxKeys then n ⟨k, h⟩ else 0) z.makes ω)))
        ≤ avg (upStep0 g x z) fun r => r.2.pot g G.maxKeys := avg_le_avg fun r hr => by
          have b := below r.2 (sup r hr).1
          have bz := below z hz
          rw [redraw_eq r.2 z.makes (by omega) fun y => F (r.1, y)]
          exact hF r.1 r.2 (sup r hr).1
      _ ≤ avg (upStep0 g x z) fun _ => z.pot g G.maxKeys := avg_le_avg fun r hr => (sup r hr).2
      _ = z.pot g G.maxKeys := Key.avg_const _ _

end MoulinHelped
