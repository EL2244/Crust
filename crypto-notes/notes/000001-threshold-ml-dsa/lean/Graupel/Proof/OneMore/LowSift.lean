import Graupel.Proof.Games.Ring.Code
import Graupel.Proof.OneMore.LowCount
import Graupel.Proof.OneMore.LowSound
import Graupel.Proof.OneMore.LowTally
open Common Common.Hop Graupel.LastMessage Graupel.Proof.Hops
/-! # Graupel: the layer sift finds a valid signature at a point that no locked attempt picked -/
noncomputable section
namespace Graupel.Proof.Sign.Low
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage
open Graupel.Proof.Games
open Graupel.OneMore (Tally tallying sift drop Over unpack present High)
open Common (Layer Nothing)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (muOf highOf length_muOf pure_le)
open Graupel.Proof.Hops.Tool.Hyb (val_bind)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q Z α β γ ρ σ κ δ : Type} {R : Q → Type} {V : Z → Type}

theorem fixed_hosting (g : (x : Q) → R x) (C : Caps) (code : κ → Code R V β γ ρ σ) (key : κ → PK)
    (last : α → κ × Tries β × σ → Prog Q R Bool) (k s) (p : Prog (Call Z γ) (Call.Reply V ρ) α) :
    fixed g (p.serve (hosting C code key) (k, s) >>= fun r => last r.1 r.2) true =
      val (fun x s => fixed g ((code k).serve C (key k) x s)) (fun o s => fixed g (last o (k, s)) true) p s :=
  (congrArg (fixed g · true) ((congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..))).trans
    (fixed_run g _ (fun o s => last o (k, s)) p s)
theorem yields_ora {h : (x : Call Z γ) → σ → PMF (x.Reply V ρ × σ)} {z : Z} {a : V z} {s} (e : h (.ora z) s = .pure (a, s))
    (F : δ → σ → ℝ≥0∞) : Yields (val (bare h) F · s) (call (Sum.inl (Call.ora z)) : Over V γ ρ _) a := fun k =>
  (val_ask (h := bare h) ..).trans ((congrArg (avg · _) e).trans (avg_pure ..))

/-! ## The notes come from calls -/
variable (C : Caps) (v : Bytes → Out) (pk : PK)
def Traced (l : List (Call Z γ)) (t : Tally) : Prop := (∀ τ ∈ t.locked, ∃ y, .use (.lock y) ∈ l ∧ y.τ = τ) ∧
  ∀ τ z, t.picks τ = some z → ∃ x m w, .use (.moment x) ∈ l ∧ x.τ = τ ∧ x.m = some m ∧ z = muOf v pk m ++ w1Encode w
theorem traced_step (x : Call Z γ) (r : x.Reply V ρ) (l t) (j : Traced v pk l t) :
    Traced v pk (listed (Call.Reply V ρ) x r l) (next C v pk x r t) := by
  have old : Traced v pk (x :: l) t := ⟨fun τ m => (j.1 τ m).imp fun _ u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩,
    fun τ z e => let ⟨y, m, w, a, b⟩ := j.2 τ z e; ⟨y, m, w, List.mem_cons_of_mem _ a, b⟩⟩
  rcases x with _ | _ | x | x <;> try exact old
  · rcases r with _ | r
    · exact old
    simp only [next]
    split_ifs
    swap; · exact old
    cases e : x.m with
    | none => exact old
    | some m =>
      refine ⟨old.1, fun τ z u => ?_⟩
      by_cases n : τ = x.τ
      · subst n
        simp only [Option.elim, update_self] at u
        obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 u
        exact ⟨x, m, _, List.mem_cons_self, rfl, e, rfl⟩
      · exact old.2 τ z ((update_of_ne n ..).symm.trans u)
  · cases r
    · exact old
    · exact ⟨fun τ m => (List.mem_cons.1 m).elim (fun e => ⟨x, List.mem_cons_self, e.symm⟩) (old.1 τ), old.2⟩
variable {v pk}
/-- More commitments than locked attempts leave one commitment at a point that none of them picked. -/
theorem unspent {l : List (Call Z γ)} {t f} (j : Traced v pk l t) (sound : Sound v pk (some f))
    (few : Few v pk (Locked v pk fun u => .use u ∈ l) (some f)) :
    ∃ e ∈ unpack f.2.ct, ¬ t.Spent (muOf v pk f.1 ++ w1Encode e.1) := by
  by_contra! all
  have named (w : High) (m : w ∈ (unpack f.2.ct).map (·.1)) : ∃ τ, Locked v pk (fun u => .use u ∈ l) (muOf v pk f.1) τ ∧
      t.picks τ = some (muOf v pk f.1 ++ w1Encode w) := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
    obtain ⟨τ, a, b⟩ := all e he
    obtain ⟨y, c, d⟩ := j.1 τ a
    obtain ⟨x, m, w, p, q, r, s⟩ := j.2 τ _ b
    exact ⟨τ, ⟨x, m, y, p, r, c, d, q, (List.append_inj s ((length_muOf ..).trans (length_muOf ..).symm)).1.symm⟩, b⟩
  choose! name a b using named
  have := Set.ncard_le_ncard_of_injOn (s := ((unpack f.2.ct).map (·.1)).toFinset)
    (t := {τ | Locked v pk (fun u => Call.use u ∈ l) (muOf v pk f.1) τ}) name
    (fun w m => a w (List.mem_toFinset.1 m)) (fun w m w' m' e => encodings.2.1 (List.append_cancel_left (Option.some.inj
      ((b w (List.mem_toFinset.1 m)).symm.trans (e ▸ b w' (List.mem_toFinset.1 m')))))) (Set.toFinite _)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (sound f rfl).2, List.length_map] at this
  exact absurd (few f rfl) (not_lt.2 this)

/-! ## The hop -/
theorem exact_of_true {E : Two.Sign.Engine} {rho A} (x : Call Top Batch) (r : Reply E.toEngine x) (h : trueSign v rho A x r) :
    exactSign v pk x r := by
  rcases x with ((((y | _) | _) | _) | _) | _ | _ <;> first | exact fun _ => h | trivial
theorem start_key {E : Two.Sign.Engine} (g : (z : Top) → z.Ans E.toEngine) :
    ∀ r ∈ (fixed g (Two.Sign.start E)).support, r.2.1.pk = ⟨r.1.rho, g (.inr (.a r.1.rho)), high r.1.T⟩ := by
  intro r h
  simp only [Two.Sign.start, Two.Sign.holder, sample, call, bind, pure, Prog.bind, fixed, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, PMF.mem_support_map_iff] at h
  obtain ⟨_, -, _, -, _, ⟨_, -, _, -, _, -, rfl⟩, _, -, _, -, _, -, _, -, rfl⟩ := h
  rfl
theorem true_of {E : Engine} (g : (z : Top) → z.Ans E) (rho) (z : Top) :
    trueTop (fun y => g (.inl (.inl (.inl (.h y))))) rho (g (.inr (.a rho))) z (g z) := by
  rcases z with (((y | _) | _) | _) | (_ | _ | _) <;> first | rfl | trivial | (rintro rfl; rfl)
theorem sift_val {E : Two.Sign.Engine} {h : (x : Call Top Batch) → σ → PMF (Reply E.toEngine x × σ)} {g : (z : Top) → z.Ans E.toEngine}
    (ora : ∀ z s, h (.ora z) s = .pure (g z, s)) (hv : v = fun y => g (.inl (.inl (.inl (.h y))))) {i : Public E.toEngine}
    (key : pk = ⟨i.rho, g (.inr (.a i.rho)), high i.T⟩) {B : Caller E.toEngine}
    (sound : Gives (trueSign v i.rho (g (.inr (.a i.rho)))) (Sound v pk) (B i))
    (few : Stays (exactSign v pk) (listed _) (fun o l => Few v pk (Locked v pk fun u => .use u ∈ l) o) (B i) [])
    {f f' : Output → σ → ℝ≥0∞} (zero : ∀ s, f none s = 0) (one : ∀ o s, f o s ≤ 1) (win : ∀ y s, Valid v pk y → f' (some y) s = 1) (s) :
    val h f (B i) s ≤ val h f' ((sift C E.toEngine).run B i) s := by
  let H (y : Bytes) : Over (Top.Ans E.toEngine) Batch Common.Dig Out := call (Sum.inl (Call.ora (Sum.inl (Sum.inl (Sum.inl (Base.h y))))))
  have hash (δ : Type) (F : δ → σ → ℝ≥0∞) (s y) : Yields (val (bare h) F · s) (H y) (v y) :=
    hv ▸ yields_ora (ora (.inl (.inl (.inl (.h y)))) s) F
  have e : val h f' ((sift C E.toEngine).run B i) s = val (bare h) (fun r s => val (bare h) f' ((sift C E.toEngine).last r.1 r.2) s)
      ((B i).serve (tallying C H) (pk, .start)) s := by
    rw [key]
    exact (val_aside ..).trans (((yields_ora (ora (.inr (.a i.rho)) s) f').map (fun A => (i, (⟨i.rho, A, high i.T⟩ : PK), Tally.start))
      fun y => (B y.1).serve (tallying C H) y.2 >>= fun r => (sift C E.toEngine).last r.1 r.2).trans (val_bind ..))
  rw [e]
  refine val_ghost (ok := trueSign v i.rho (g (.inr (.a i.rho)))) (next := next C v pk) (emb := fun t => (pk, t))
    (val_tallying C pk hash) (fun x s y m => ?_) (fun o t s ⟨l, _, a, b, j⟩ => ?_) _ _ _
    (Stays.join (fun x r u => ⟨exact_of_true x r u, u⟩) (traced_step C v pk) _ _ _ _ few
      (sound.stays (note := fun _ _ (u : Unit) => u) ()) ⟨nofun, nofun⟩)
  · rcases x with z | _ | _ <;> try trivial
    rw [ora] at m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact hv ▸ true_of g i.rho z
  · rcases o with _ | y
    · exact (zero s).trans_le zero_le
    refine (one _ s).trans (Eq.ge ((yields_digest (hash _ f' s) pk y.1 _).trans ((val_ret ..).trans ?_)))
    obtain ⟨e, he, free⟩ := unspent j b a
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun e : High × Sig =>
      decide (¬ t.Spent (muOf v pk y.1 ++ w1Encode e.1) ∧ Common.weight e.2.h ≤ 55))).2
      ⟨e, he, decide_eq_true ⟨free, ((b y rfl).1 e he).2.1⟩⟩)
    have ok : Valid v pk (y.1, d.2) := ((b y rfl).1 d (List.mem_of_find?_eq_some hd)).1
    exact (congrArg (fun o : Option (High × Sig) => f' (o.map fun e : High × Sig => (y.1, e.2)) s) hd).trans (win (y.1, d.2) s ok)
theorem sift_le (E : Two.Sign.Engine) (B : Caller E.toEngine)
    (sound : ∀ v A i, Gives (trueSign v i.rho A) (Sound v ⟨i.rho, A, high i.T⟩) (B i))
    (few : ∀ v pk i, (key i.rho i.T).encode = pk.encode →
      Stays (exactSign v pk) (listed _) (fun o l => Few v pk (Locked v pk fun u => .use u ∈ l) o) (B i) []) :
    (Two.Up.Held.signed C E present).chance B ≤ (Two.Sign.Blind.sign C E).chance ((sift C E.toEngine).run B) := by
  have := @Up.Sums.top_countable E.toEngine
  rw [Two.Up.Held.signed, Two.Sign.Blind.sign, chance_on, chance_on]
  generalize hB : (sift C E.toEngine).run B = B'
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, fixed_map, Core.avg_map, Core.avg_map]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨i, k⟩ := r
  have key : k.1.pk = _ := start_key g _ hr
  refine (fixed_hosting g C (signing C E.toEngine) (·.1.pk) (fun o s => present o s.1.1.pk s.2.1.mus) k _ (B i)).trans_le
    (le_of_le_of_eq ?_ (fixed_hosting g C (signing C E.toEngine) (·.1.pk)
      (fun o s => (signing C E.toEngine s.1).forges s.1.1.pk o (blank s.2)) k _ (B' i)).symm)
  subst hB
  refine sift_val C (fun z s => ((Yields.call g z).map _).fixed) rfl key (key ▸ sound _ _ i) (few _ _ i (by rw [key]; rfl))
    (fun s => PMF.pure_apply_of_ne _ _ (by simp)) (fun _ _ => PMF.coe_le_one ..) (fun y s ok => ?_) _
  rw [(yields_forges _ _ _ _ fun y => Yields.call g _).fixed]
  have yes : forgesOf (fun y => g (.inl (.inl (.inl (.h y))))) k.1.pk (some y) [] = true := decide_eq_true ⟨ok, List.not_mem_nil⟩
  exact (congrArg (PMF.pure · true) yes).trans (PMF.pure_apply_self _)
end Graupel.Proof.Sign.Low
namespace Graupel.OneMore
open Graupel.Proof.Sign.Low
attribute [local irreducible] Stays Does Layer.run in
theorem sifted : Sifted := fun un _ F T N C n A =>
  sift_le caps engine _ (fun v M i => sound_handed v M F T N C n un A i) fun _ _ i e => few_caller _ caps 0 _ _ i e
end Graupel.OneMore
