-- Counterpart under static corruption: `MoulinHelped.Proof.LinkMachClash`.
import Common.Hops.Proof.On
import Common.Hops.Proof.ToolsHold
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachCount
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachHit
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open Common.Hop (Seen logger Apart)
open scoped ENNReal
variable {Z β : Type} {V : Z → Type} {G : Setup} (k : Kit G)

theorem avg_logger (g : (z : Z) → V z) (w : Z → Bool) (p : Prog Z V β) (l : Seen V) {F : β → ℝ≥0∞} {F' : β × Seen V → ℝ≥0∞}
    (h : ∀ r ∈ (fixed g p).support, ∀ l', l ⊆ l' → F r ≤ F' (r, l')) : avg (fixed g p) F ≤ avg (fixed g (p.serve (logger w) l)) F' := by
  induction p generalizing l with
  | ret a => exact (avg_pure ..).trans_le ((h a ((PMF.mem_support_pure_iff ..).2 rfl) l (List.Subset.refl _)).trans_eq (avg_pure ..).symm)
  | draw p f ih =>
    refine (avg_bind ..).trans_le (le_trans ?_ (avg_bind ..).ge)
    exact avg_le_avg (p := p) fun b m => ih b l fun r u => h r ((PMF.mem_support_bind_iff ..).2 ⟨b, m, u⟩)
  | ask z f ih => exact ih (g z) _ fun r u l' s => h r u l' (List.Subset.trans (by split_ifs <;> simp) s)
theorem logged_on {I Q α σ : Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (o : Q → Bool) (w : Z → Bool) (fin : Bool → σ → Seen V → Prop) : (Game.on ν f h l).logged o w fin =
    .on ν ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (logger w) [])
      (fun x (s : σ × Seen V) => if o x then (fun r => (r.1, r.2, s.2)) <$> h x s.1
        else (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve (logger w) s.2)
      fun a s => (fun r => decide (fin r.1 s.1 r.2)) <$> (l a s.1).serve (logger w) s.2 := by
  simp only [Game.logged, Game.on, raise_lower]; rfl
def mark : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z → Bytes | .inr (.pub (.hash _)), y => List.ofFn (n := 64) y | _, _ => []
theorem mark_spread (z z' : Ora ⊕ Cell) (y') (h : watch z) :
    (laws Ora.law Cell.law z).toOuterMeasure {y | mark z y = mark z' y'} ≤ .ofReal (1 / 2 ^ 512) := by
  rcases z with z | (x | _ | _) | _ | _ | _ <;> try cases h
  refine le_trans ?_ (nonce_mass (integer (mark z' y')))
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact (unif (Fin 64 → Fin 256)).toOuterMeasure.mono fun y (e : List.ofFn y = _) => congrArg integer e
def Covers (σ : Mach G) (l : Seen (Two Ora.Ans Cell.Ans)) : Prop :=
  ∀ x ∈ σ.1.2.2.hashes, ∃ y : Dig, (⟨.inr (.pub (.hash x.1)), y⟩ : (z : Ora ⊕ Cell) × Two Ora.Ans Cell.Ans z) ∈ l ∧ x.2 = List.ofFn y
theorem note_hashes (l : Log) (s : HiddenStore G) (x : SecretCall G) (y) (h : ∀ b, x ≠ .hash b) : (l.note k s x y).hashes = l.hashes := by
  have op (l : Log) (s : HiddenStore G) (b y) : (l.open s b y).hashes = l.hashes := by
    unfold Log.open; cases b.getLeft?.filter (· ∉ s.shownKems) <;> rfl
  cases x <;> try rfl
  · exact (h _ rfl).elim
  · simp only [Log.note]
    split
    · exact op ..
    · split_ifs
      exacts [rfl, op ..]
  · exact op ..
theorem hashes_same (g) (x : Vault G) (σ : Mach G) (h : ∀ y u, x ≠ .sec (.hash y) u) :
    At g (fun r => r.2.1.2.2.hashes = σ.1.2.2.hashes) (hostM k x σ) := by
  have u : Only (fun y => ∀ b, y ≠ .inr (.hash b)) (x.answer false) := by
    rcases calm_answer x with c | ⟨y, u, rfl, -⟩
    · exact c.mono fun y c b e => by subst e; exact c trivial
    · exact ⟨fun b e => h b (by cases e; exact u) (by cases e; rfl), fun _ => trivial⟩
  refine at_map (at_only (h := low k) (fun σ => σ.2.2.hashes) (fun y s c => ?_) u σ.1)
  rcases y with y | y
  · exact at_map (at_any fun _ => rfl)
  · simp only [low, noted, onCell, Hop.via_map]
    exact at_map (at_map (at_any fun _ => note_hashes k _ _ _ _ fun b e => c b (congrArg _ e)))
end MoulinHelped.Adaptive.OnBytes.Linking.Mch
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open Common.Hop (Seen logger Apart)
open MoulinHelped.Adaptive.OnBytes.Linking.Mch
theorem clash : Clash := fun G k α last ok B v N n hv sends hn => by
  let Γ := mach k last fun _ σ => σ.1.2.2.Clash
  have profile : Γ.Profile Vault.isOra (fun _ => false) fun _ => 1 := fun x σ h =>
    let ⟨f, e, u⟩ := host_ora k x σ h
    ⟨lower f, (congrArg lower e).trans (lower_map ..), fun _ => weigh_lower u⟩
  have owns := tools.owns _ _ _ _ _ _ _ _ Γ Vault.isOra (onSide watch) B N sends
  have own : Γ.Own Vault.isOra (onSide watch) B n := owns.2.2 N n hn (owns.2.1 (fun _ m => m) N
    ⟨fun _ => Law.spends_of_calls (k := 0) (calls_lower fun _ _ => trivial) (Nat.zero_le _) fun _ _ l => by omega,
      fun x σ m h => Law.spends_of_calls (calls_lower ((calls_host k x σ).resolve_right h)) (Nat.le_add_left ..) fun _ _ l => by omega,
      fun a σ m => calls_lower (calls_only (only_map _ (only_ora _)) m)⟩)
  refine le_trans ?_ ((((tools.collides _ _ _ _ Γ Vault.isOra watch B).2 v 1 n profile hv).1 _ mark _ (by positivity)
    (fun z z' y' h _ _ => mark_spread z z' y' h)).1 own |>.trans (le_max_right ..))
  refine le_of_le_of_eq ?_ (congrArg (Game.chance · B) (logged_on (laws Ora.law Cell.law) (firstM k) (hostM k) _ _ watch _)).symm
  rw [mach_eq]
  refine on_le _ (fun _ s t => t.1 = s ∧ Covers s t.2) (fun g F F' h => ?_) (fun g x s t F F' r h => ?_) (fun g a s t r => ?_) B
  · rw [fixed_map (p := Prog.serve _ _ _), avg_map]
    have first : At g (fun y => y.2.1.2.2.hashes = []) (firstM k) := at_map (at_map (at_any fun _ => rfl))
    exact avg_logger g watch _ _ fun r m l' _ => h _ _ _ ⟨rfl, fun x u => by rw [first r m] at u; cases u⟩
  · obtain ⟨rfl, c⟩ := r
    by_cases hx : ∃ y u, x = .sec (.hash y) u
    · obtain ⟨y, u, rfl⟩ := hx
      refine (avg_pure ..).trans_le (le_trans (h _ _ _ ⟨rfl, fun x m => ?_⟩) (Eq.ge (avg_pure ..)))
      rcases List.mem_append.1 m with m | m
      · exact (c x m).imp fun _ u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩
      · rw [List.mem_singleton.1 m]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have same := hashes_same k g x t.1 fun y u e => hx ⟨y, u, e⟩
      split_ifs
      · rw [fixed_map (p := hostM k x t.1), avg_map]
        exact avg_le_avg fun r m => h _ _ _ ⟨rfl, fun x u => c x (same r m ▸ u)⟩
      · rw [fixed_map (p := Prog.serve _ _ _), avg_map]
        exact avg_logger g watch _ _ fun r m l' s => h _ _ _ ⟨rfl, fun x u => (c x (same r m ▸ u)).imp fun _ u => ⟨s u.1, u.2⟩⟩
  · obtain ⟨rfl, c⟩ := r
    rw [← avg_true, ← avg_true, fixed_map (p := Prog.serve _ _ _), avg_map]
    refine avg_logger g watch _ _ fun b m l' s => ?_
    rcases b with _ | _
    · exact zero_le
    · have : t.1.1.2.2.Clash := by
        simpa using at_map (g := g) (U := fun b => b = true → t.1.1.2.2.Clash) (at_any fun _ => by simp) true m
      obtain ⟨x, mx, y, my, ne, e⟩ := this
      obtain ⟨a, ma, ea⟩ := c x mx; obtain ⟨b, mb, eb⟩ := c y my
      have : ¬ Apart mark l' := fun u => ne (by simpa using u _ (s ma) _ (s mb) (ea.symm.trans (e.trans eb)))
      exact le_of_eq (congrArg indB (@decide_eq_true _ (propDecidable _) this)).symm
end MoulinHelped.Adaptive.OnBytes.Linking
