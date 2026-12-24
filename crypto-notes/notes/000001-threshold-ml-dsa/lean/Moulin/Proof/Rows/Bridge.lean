import Moulin.Proof.Chain.BridgeAll
import Moulin.Proof.Rows.Games
import Moulin.Proof.Rows.Tree
open Common Common.Hop Shared.Games.Lifted Moulin.Proof.Chain
noncomputable section
namespace Moulin.Proof.Rows
open Shared.Games
theorem gram'_eq (k : Class) (s : Pair) (i : Fin 256) : gram' k.row s i = paired 1 16 s s i := by
  cases k <;> simp only [gram', gram, paired, Class.row] <;> push_cast <;> omega
theorem passes_iff (k k' : Class) (s : Pair) : Passes k.row s ↔ Passes k'.row s := by
  simp only [Passes, gram'_eq]; cases k <;> cases k' <;> rfl
end Moulin.Proof.Rows
end
noncomputable section
namespace Moulin.Proof.Trees.Mix
export Moulin.Proof.Rows (step signs reply ideal single core Tests Moves Plants Guards Dithers Tilts Sets Swaps number kind)
open Classical Function Shared.Games Moulin.Proof.Box Moulin.Proof.Chain
variable {n : ℕ} (ξ : Fin n → Block)

def Fine (own : Fin n → ℕ) (K : Finset (Fin n)) (U O : Finset (Fin n × Fin 4)) (no : ℕ) (i : Fin 4) (τ : Attempt) : Prop :=
  ∃ B ∈ K, τ.gn = B ∧ (own B = no ∧ B.val % 2 = no % 2) ∧ ((B, i) ∈ U → τ.stage = .done) ∧ (τ.stage ≠ .made → (B, i) ∈ O) ∧ Steered τ.stage
def Inv (M : ℕ) (t : Attempts) (K : Finset (Fin n)) (U : Finset (Fin n × Fin 4)) : Prop := ∃ own O,
  U ⊆ O ∧ O.card ≤ t.mus.length ∧ t.mus.length ≤ M ∧ (∀ B ∈ K, B.val < 2 * t.blocks.length) ∧ (∀ x ∈ U, x.1 ∈ K) ∧
  ∀ e ∈ t.blocks, ∀ i, Fine own K U O e.1 i (e.2 i)
variable {ξ} {M : ℕ} {t : Attempts} {K : Finset (Fin n)} {U U' O O' : Finset (Fin n × Fin 4)} {own : Fin n → ℕ} {no : ℕ}
  {i : Fin 4} {τ : Attempt}
theorem inv_start : Inv (n := n) M ⟨[], []⟩ ∅ ∅ :=
  ⟨fun _ => 0, ∅, subset_rfl, le_rfl, zero_le, by simp, by simp, by simp⟩
theorem Inv.cap (h : Inv M t K U) : U.card ≤ M := by
  obtain ⟨_, _, a, b, c, -⟩ := h
  exact (Finset.card_le_card a).trans (b.trans c)
theorem fine_put (h : ∀ e ∈ t.blocks, ∀ i, Fine own K U O e.1 i (e.2 i)) {B} (hB : own B = no)
    (hU : ∀ x ∈ U', x = (B, i) ∨ x ∈ U) (hO : O ⊆ O') (new : Fine own K U' O' no i τ) :
    ∀ e ∈ (t.put no i τ).blocks, ∀ j, Fine own K U' O' e.1 j (e.2 j) := by
  intro e he j
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  have old (ne : d.1 = no → j ≠ i) : Fine own K U' O' d.1 j (d.2 j) := by
    obtain ⟨C, k, g, o, u, m, s⟩ := h d hd j
    refine ⟨C, k, g, o, fun x => u ((hU _ x).resolve_left fun e => ?_), fun x => hO (m x), s⟩
    obtain ⟨rfl, rfl⟩ := e
    exact ne (o.1.symm.trans hB) rfl
  split_ifs with c
  · by_cases e : j = i
    · subst e; simpa only [update_self] using new
    · simpa only [update_of_ne e, c] using old fun _ => e
  · exact old fun e => (c e).elim
theorem Inv.opened (h : Inv M t K U) (g : t.get no i = some τ) (made : τ.stage = .made) (room : t.mus.length < M)
    {mu w p} (hp : ∀ x ∈ p, Picked x.c) : Inv M { t.put no i { τ with stage := .opened mu w p } with mus := mu :: t.mus } K U := by
  obtain ⟨own, O, a, b, -, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, -, -⟩ := f x hx i
  refine ⟨own, insert (B, i) O, a.trans (Finset.subset_insert ..), (Finset.card_insert_le ..).trans (Nat.succ_le_succ b),
    room, fun B k => (d B k).trans_eq (congrArg _ length_put.symm), e, fine_put f o.1 (fun _ => .inr) (Finset.subset_insert ..)
      ⟨B, k, gn, o, fun m => ?_, fun _ => Finset.mem_insert_self .., hp⟩⟩
  cases made.symm.trans (u m)
theorem Inv.gated (h : Inv M t K U) (g : t.get no i = some τ) {mu w p} (st : τ.stage = .opened mu w p) (c gv) :
    Inv M (t.put no i { τ with stage := .gated mu w p c gv }) K U := by
  obtain ⟨own, O, a, b, r, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := f x hx i
  rw [st] at u m s
  exact ⟨own, O, a, b, r, fun B k => (d B k).trans_eq (congrArg _ length_put.symm), e, fine_put f o.1 (fun _ => .inr) subset_rfl
    ⟨B, k, gn, o, fun z => (by cases u z), fun _ => m (by simp), s⟩⟩
theorem Inv.done (h : Inv M t K U) (g : t.get no i = some τ) {mu w p c gv} (st : τ.stage = .gated mu w (some p) c gv) :
    ∃ B ∈ K, τ.gn = B ∧ B.val % 2 = no % 2 ∧ (B, i) ∉ U ∧ Picked p.c ∧ Inv M (t.put no i { τ with stage := .done }) K (insert (B, i) U) := by
  obtain ⟨own, O, a, b, r, d, e, f⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := f x hx i
  rw [st] at u m s
  have mem := m (by simp)
  refine ⟨B, k, gn, o.2, fun z => (by cases u z), s p rfl, own, O, Finset.insert_subset mem a, b, r,
    fun B k => (d B k).trans_eq (congrArg _ length_put.symm), fun y hy => ?_, fine_put f o.1 (fun _ => Finset.mem_insert.1) subset_rfl
      ⟨B, k, gn, o, fun _ => rfl, fun _ => mem, trivial⟩⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  exacts [k, e y hy]
theorem Inv.made (h : Inv M t K U) (B : Fin n) (hB : B.val = 2 * t.blocks.length + no % 2) : B ∉ K ∧
    (∀ f : Fin 4 → Attempt, (∀ i, (f i).gn = B ∧ (f i).stage = .made) →
      Inv M { t with blocks := t.blocks ++ [(no, f)] } (insert B K) U) ∧
    ∀ ξ b, fill (update ξ B b) t = fill ξ t := by
  obtain ⟨own, O, a, b, r, d, e, f⟩ := h
  have new : B ∉ K := fun k => by have := d B k; omega
  refine ⟨new, fun g hg => ⟨update own B no, O, a, b, r, fun C k => ?_, fun y hy => Finset.mem_insert_of_mem (e y hy),
    fun x hx j => ?_⟩, fun ξ c => ?_⟩
  · rw [List.length_append, List.length_singleton]
    rcases Finset.mem_insert.1 k with rfl | k
    · omega
    · have := d C k; omega
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨C, k, gn, o, z⟩ := f x hx j
      exact ⟨C, Finset.mem_insert_of_mem k, gn, ⟨(update_of_ne (fun e : C = B => new (e ▸ k)) ..).trans o.1, o.2⟩, z⟩
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨B, Finset.mem_insert_self .., (hg j).1, ⟨update_self .., by dsimp only; omega⟩, fun u => (new (e _ u)).elim,
        fun m => (m (hg j).2).elim, (hg j).2 ▸ trivial⟩
  · refine congrArg (Attempts.mk · t.mus) (List.map_congr_left fun x hx => congrArg _ (funext fun j => ?_))
    obtain ⟨C, k, gn, -⟩ := f x hx j
    simp only [fillTry, gn, atPlace_val, update_of_ne fun e : C = B => new (e ▸ k)]
end Moulin.Proof.Trees.Mix
end
noncomputable section
namespace Moulin.Proof.Trees.Mix
open Classical Function Moulin.Proof.Renyi.Ad Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss.Core (avg_map avg_bind' avg_const avg_prod coin_true)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (RealPair coin)
open scoped ENNReal
variable (C : Caps) (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq) (cls : Class) (rho : Key) (set : Cover) (Smax : Class → ℝ)

def world : Bool → Fin (2 * C.blocks) → Acts layout (Fp × Chal)
  | true, B => acts (kind B).row s (Smax (kind B)) | false, B => (acts (kind B).row s (Smax (kind B))).sim
def host (w : Bool) (x : Ask) (σ : Pair × State) : PMF (x.Reply × Pair × State) :=
  fixed g ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2)
variable {C g s A T cls rho set Smax}
theorem host_use {w u t} {γ : Type} {p : Common.P γ} {v : γ → u.Value} {t' : γ → Attempts}
    (h : late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) = (fun x => some (v x, t' x, set)) <$> p) (F) :
    avg (host C g w (.use u) (named s A T cls rho set t)) F =
      avg (fixed g p) fun x => F (some (v x), named s A T cls rho set (t' x)) := by
  have e : code C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h, fixed_map', Shared.Gauss.Core.avg_map]
theorem host_none {w u t} (h : late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) = pure none) :
    host C g w (.use u) (named s A T cls rho set t) = .pure (none, named s A T cls rho set t) := by
  have e : code C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h]; rfl
variable {t : Attempts} {K : Finset (Fin (2 * C.blocks))} {U : Finset (Fin (2 * C.blocks) × Fin 4)}
variable (g s A T cls rho set Smax) in
abbrev Is (x : Ask) (t : Attempts) (K : Finset (Fin (2 * C.blocks))) (U : Finset (Fin (2 * C.blocks) × Fin 4)) : Prop :=
  Kind Nonce.rho source.x (world C s Smax) (host C g) (fun ξ t => named s A T cls rho set (fill ξ t)) (Inv C.opens) x t K U
theorem is_none (inv : Inv C.opens t K U) {u}
    (h : ∀ w (ξ : Fin (2 * C.blocks) → Block), late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (fill ξ t, set) = pure none) :
    Is g s A T cls rho set Smax (.use u) t K U :=
  .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w ξ F => by
    rw [host_none (h w ξ), avg_pure, avg_pure]
theorem of_get_fill {n : ℕ} {ξ : Fin n → Block} {no i τ'} (h : (fill ξ t).get no i = some τ') :
    ∃ τ, t.get no i = some τ ∧ τ.stage = τ'.stage := by
  obtain ⟨τ, e, rfl⟩ := Option.map_eq_some_iff.1 ((get_fill ξ t no i).symm.trans h)
  exact ⟨τ, e, rfl⟩
theorem get_fill_of {n : ℕ} (ξ : Fin n → Block) {no i τ} (h : t.get no i = some τ) :
    (fill ξ t).get no i = some (fillTry ξ i τ) := by rw [get_fill, h]; rfl
theorem is_next1 (inv : Inv C.opens t K U) (no i msg aw sh) :
    Is g s A T cls rho set Smax (.use (.commit no i msg aw sh)) t K U := by
  by_cases ok : ∃ τ, t.get no i = some τ ∧ τ.stage = .made ∧ t.mus.length < C.opens
  · obtain ⟨τ, h, st, room⟩ := ok
    refine .idle ((fixed g (opening (kind no).row ⟨rho, A, high T⟩ set msg aw sh)).map fun x => (some x.2.1,
      { t.put no i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus })) (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.opened h st room (leaves_fixed' g (opening_picked msg aw sh) x hx)
    · rw [host_use (late_next1 (mode_ne w) (get_fill_of ξ h) st room msg aw sh), Shared.Gauss.Core.avg_map]
      refine congrArg _ (funext fun x => congrArg (fun b => F (_, named s A T cls rho set ⟨b, _⟩)) ?_)
      exact congrArg Attempts.blocks (put_fill ξ t no i { τ with stage := .opened x.1 x.2.1 x.2.2 })
  · refine is_none inv fun w ξ => late_next1_none fun τ' h st room => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, e, e'.trans st, room⟩
theorem is_next2 (inv : Inv C.opens t K U) (no i c) : Is g s A T cls rho set Smax (.use (.test no i c)) t K U := by
  by_cases ok : ∃ τ mu w p, t.get no i = some τ ∧ τ.stage = .opened mu w p
  · obtain ⟨τ, mu, v, p, h, st⟩ := ok
    refine .idle ((unif Fp).map fun gv => (some gv, t.put no i { τ with stage := .gated mu v p c gv }))
      (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.gated h st c x
    · rw [host_use (late_next2 (get_fill_of ξ h) st c), Shared.Gauss.Core.avg_map, fixed_sample']
      exact congrArg _ (funext fun gv => congrArg (fun b => F (_, named s A T cls rho set b))
        (put_fill ξ t no i { τ with stage := .gated mu v p c gv }))
  · refine is_none inv fun w ξ => late_next2_none fun τ' h mu v p st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, e, e'.trans st⟩
theorem is_block (inv : Inv C.opens t K U) (no a) : Is g s A T cls rho set Smax (.use (.block no a)) t K U := by
  by_cases ok : t.blocks.lookup no = none ∧ t.blocks.length < C.blocks
  · have lt : 2 * t.blocks.length + no % 2 < 2 * C.blocks := by have := ok.2; omega
    obtain ⟨new, keep, same⟩ := inv.made (no := no) ⟨_, lt⟩ rfl
    let blank (e : Fin 4 → Both Fp) (i : Fin 4) : Attempt :=
      ⟨0, 2 * t.blocks.length + no % 2, 0, a i, (fun k => ((e i).1 k).valMinAbs, fun k => ((e i).2 k).valMinAbs), 0, .made⟩
    refine .make _ new ((unif _).map fun e => (some fun i => (blank e i).e, { t with blocks := t.blocks ++ [(no, blank e)] }))
      (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact keep _ fun _ => ⟨rfl, rfl⟩
    · rw [host_use ((late_block a).trans (if_pos ⟨by rw [lookup_fill, ok.1]; rfl, (length_fill ξ t).trans_lt ok.2⟩)),
        fixed_sample', made, Shared.Gauss.Core.avg_map, avg_prod]
      refine congrArg _ (funext fun b => ?_)
      rw [Shared.Gauss.Core.avg_map]
      refine congrArg _ (funext fun e => congrArg (fun l => F (_, named s A T cls rho set ⟨l, _⟩)) ?_)
      refine .trans ?_ (List.map_append ..).symm
      refine congrArg₂ _ (congrArg Attempts.blocks (same ξ b).symm) (congrArg (fun f => [(no, f)]) (funext fun i => ?_))
      have : atPlace (update ξ ⟨_, lt⟩ b) (2 * t.blocks.length + no % 2) = b := (atPlace_val _ ⟨_, lt⟩).trans (update_self ..)
      simp only [fillTry, blank, this]
  · refine is_none inv fun w ξ => (late_block a).trans (if_neg fun h => ok ⟨?_, (length_fill ξ t).symm.trans_lt h.2⟩)
    exact Option.map_eq_none_iff.1 ((lookup_fill ξ t no).symm.trans h.1)
theorem is_next3 (ch : ∀ w B, Chances (world C s Smax w B)) (inv : Inv C.opens t K U) (no i) :
    Is g s A T cls rho set Smax (.use (.release no i)) t K U := by
  by_cases ok : ∃ τ mu w p gv, t.get no i = some τ ∧ τ.stage = .gated mu w (some p) p.c gv
  · obtain ⟨τ, mu, v, p, gv, h, st⟩ := ok
    obtain ⟨B, old, gn, par, free, picked, keep⟩ := inv.done h st
    have hk : kind no = kind B := by unfold kind; rw [par]
    refine .use B i (gv, p.c) old free Pair _
      (meas_seen (kind no).row A i (centre (kind no).row { τ with x := 0 }) (v + scale p.c T))
      (fun o => some (o.map fun Z => modq Z.1)) _ keep fun w ξ F => ?_
    have x : (fillTry ξ i τ).x = slice (Block.nonce (ξ B)) i := by simp only [fillTry, gn, atPlace_val]
    have put := put_fill ξ t no i { τ with stage := .done }
    have law (pa : PMF Bool) (pz : PMF Pair) (t' : Attempts) (e : late C (mode w) s (kind no).row ⟨rho, A, high T⟩ T (.release no i)
        (fill ξ t, set) = sample pa >>= fun acc => sample pz >>= fun Z =>
          pure (some (if acc then some (modq Z.1) else none, t', set))) {y : ℝ} (hy : pa true = .ofReal y) (h0 : 0 ≤ y) :
        avg (host C g w (.use (.release no i)) (named s A T cls rho set (fill ξ t))) F =
          .ofReal y * avg pz (fun Z => F (some (some (modq Z.1)), named s A T cls rho set t')) +
          .ofReal (1 - y) * F (some none, named s A T cls rho set t') := by
      rw [host_use (p := sample pa >>= fun acc => sample pz >>= fun Z => pure (acc, Z))
        (v := fun x => if x.1 then some (modq x.2.1) else none) (t' := fun _ => t') (e.trans (by
          simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]))]
      simp only [fixed_bind', fixed_sample', fixed_pure', avg_bind']
      rw [avg_bool hy h0]
      simp only [pure, avg_pure, if_true, Bool.false_eq_true, if_false, Shared.Gauss.Core.avg_const]
    have c := ch w B i (gv, p.c) (source.x (ξ B))
    rw [law _ _ _ (late_next3 (get_fill_of ξ h) st) (y := (world C s Smax w B).p i (gv, p.c) (source.x (ξ B))) ?_ c.1,
      blur_eq _ _ _ _ (ξ B) x _ _ (world C s Smax w B) (gv, p.c) ?_, ← put]
    · rfl
    · cases w
      · exact (Prod.ext (smul_zero _) (smul_zero _)).trans (if_neg fun h => nomatch h).symm
      · rw [hk]; exact (shift_real (kind B) s (Smax (kind B)) i gv picked).trans (if_pos rfl).symm
    · cases w
      · rw [if_neg fun h => nomatch h]; rw [hk]; exact coin_true c.2
      · rw [if_pos (show mode true = .split from rfl), x]; rw [hk]; exact gate_real _ s (Smax (kind B)) i gv picked (ξ B)
  · refine is_none inv fun w ξ => late_next3_none fun τ' h mu v p gv st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, gv, e, e'.trans st⟩
theorem is_kind (ch : ∀ w B, Chances (world C s Smax w B)) (x : Ask) (inv : Inv C.opens t K U) :
    Is g s A T cls rho set Smax x t K U := by
  rcases x with y | ⟨c, k⟩ | u
  · refine .idle ((fixed g (Chain.read set y)).map (·, t)) (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
  · exact .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w ξ F =>
      (avg_pure _ _).trans (avg_pure (none, t) fun r => F (r.1, named s A T cls rho set (fill ξ r.2))).symm
  · cases u
    exacts [is_block inv .., is_next1 inv .., is_next2 inv .., is_next3 ch inv ..]
end Moulin.Proof.Trees.Mix
end
noncomputable section
namespace Moulin.Proof.Trees.Mix
open Moulin.Proof.Rows (passes_iff)
open Classical Function MeasureTheory Moulin.Proof.Renyi.Ad Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss.Core (avg_bind' avg_map avg_const avg_mono avg_add avg_mul avg_zero val_ret val_draw val_ask)
open Shared.Gauss (Chal Key)
open Common.Hop (Tools val)
open scoped ENNReal

def closing (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (true → ∀ k, Good k σ.2.A))) <$> ending o σ.2
variable {C : Caps} {L : Constants} (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq)
def worth (C : Caps) (w : Bool) : Prog Ask Ask.Reply Claim → Pair × State → ℝ≥0∞ :=
  val (host C g w) fun o σ => fixed g (closing o σ) true
def tilted (C : Caps) (L : Constants) (y : ℝ≥0∞) : ℝ≥0∞ :=
  .ofReal (L.s0 ^ min (2 * C.blocks) C.opens * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * y ^ (511 / 512 : ℝ) +
    (min (2 * C.blocks) C.opens : ℕ) * .ofReal L.eps
theorem worth_fails {cls : Class} (h : ¬ Passes cls.row s) (rho w) (p : Prog Ask Ask.Reply Claim) (set t) :
    worth g C w p (named s A T cls rho set t) = 0 := by
  unfold worth
  induction p generalizing set t with
  | ret a =>
    have e : decide (∀ n ∈ (named s A T cls rho set t).2.named, Passes n.1.row (named s A T cls rho set t).1 ∧
      (true → ∀ k, Good k (named s A T cls rho set t).2.A)) = false := decide_eq_false fun k => h (k _ rfl).1
    rw [Shared.Gauss.Core.val_ret, closing, e, fixed_map', ← avg_ind, Shared.Gauss.Core.avg_map]
    simp only [Bool.and_false]; exact avg_zero _
  | draw q k ih => simp only [Shared.Gauss.Core.val_draw, ih, avg_zero]
  | ask x k ih =>
    rw [Shared.Gauss.Core.val_ask]
    rcases x with y | ⟨c, k⟩ | u
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      exact (congrArg _ (funext fun o => ih o set t)).trans (avg_zero _)
    · exact (avg_pure _ _).trans (ih none set t)
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      refine (congrArg _ (funext fun o => ?_)).trans (avg_zero _)
      rcases o with _ | o
      exacts [ih none set t, ih (some o.1) o.2.2 o.2.1]
theorem worth_named (G : Gates) (TG : 1 ≤ L.s0 ∧ 1 ≤ L.σ ∧ 0 ≤ L.eps ∧ Family.Holds L.s0 L.σ L.eps) (mixes : Mixes) (cls rho set) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (named s A T cls rho set ⟨[], []⟩) ≤ tilted C L (worth g C false p (named s A T cls rho set ⟨[], []⟩)) := by
  by_cases h : Passes cls.row s
  · choose bb Smax cap ρ0 gate using fun k => G k s ((passes_iff cls k s).1 h)
    have c (B : Fin (2 * C.blocks)) : Chances (acts (kind B).row s (Smax (kind B))) := fun j a x =>
      ⟨(gate _).2.2.2.2.2.2.nonneg j a x, (gate _).2.2.2.2.2.2.le_one j a x⟩
    have c' (B : Fin (2 * C.blocks)) : Chances (acts (kind B).row s (Smax (kind B))).sim := fun j a _ =>
      ⟨((gate _).2.2.2.2.2.2.g_pos j a).le, ((gate _).2.2.2.2.2.2.g_le j a).trans (by norm_num)⟩
    have concl := TG.2.2.2 (Fin 11264) (Fin 4) (Fp × Chal) (Fin (2 * C.blocks)) layout mixer
      (fun B => acts (kind B).row s (Smax (kind B))) (fun B => bb (kind B)) (fun B => Smax (kind B)) (fun B => cap (kind B))
      (fun B => ρ0 (kind B)) (Fintype.card_fin _) mixes (Fintype.card_fin _).le fun B => gate _
    have := prog_bound (A := world C s Smax) (w := true) (w' := false) (h := host C g)
      (fill := fun ξ t => named s A T cls rho set (fill ξ t)) (fin := fun o σ => fixed g (closing o σ) true)
      source_even rfl concl c c' (fun _ _ _ => Inv.cap) (fun x t K U => is_kind (fun | true => c | false => c') x)
      (fun o t => ⟨fixed g (closing o (named s A T cls rho set t)), fun _ => rfl⟩) p inv_start default
    rwa [show (((512 : ℕ) : ℝ) - 1) / (512 : ℕ) = 511 / 512 by norm_num, Nat.cast_ofNat (R := ℝ)] at this
  · rw [worth_fails g s A T h]; exact zero_le
theorem worth_start (tools : Tools) (G : Gates) (TG : 1 ≤ L.s0 ∧ 1 ≤ L.σ ∧ 0 ≤ L.eps ∧ Family.Holds L.s0 L.σ L.eps) (mixes : Mixes) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (s, .start A T) ≤ tilted C L (worth g C false p (s, .start A T)) := by
  induction p with
  | ret a =>
    rw [worth, Shared.Gauss.Core.val_ret]
    exact (PMF.pure_apply_of_ne false true (by simp)).trans_le zero_le
  | draw q k ih =>
    simp only [worth, Shared.Gauss.Core.val_draw]
    exact avg_power tools (by norm_num) (by norm_num) q ih
  | ask x k ih =>
    have step (w) (r) (e : host C g w x (s, .start A T) = .pure r) :
        worth g C w (.ask x k) (s, .start A T) = worth g C w (k r.1) r.2 := by
      rw [worth, Shared.Gauss.Core.val_ask, e, avg_pure]
    rcases x with y | ⟨cls, rho⟩ | u
    · rw [step true (g y, s, .start A T) rfl, step false (g y, s, .start A T) rfl]; exact ih _
    · rw [step true (some T, named s A T cls rho (fun _ => none) ⟨[], []⟩) rfl,
        step false (some T, named s A T cls rho (fun _ => none) ⟨[], []⟩) rfl]
      exact worth_named g s A T G TG mixes ..
    · rw [step true (none, s, .start A T) rfl, step false (none, s, .start A T) rfl]; exact ih _

def run (C : Caps) (w : Bool) (B : Chain.Inner) : Common.P Bool :=
  play opener (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2) closing B
theorem chance_eq (w : Bool) (B : Chain.Inner) : (core C (mode w) true).chance B =
    (lazy (fun _ : Bytes => unif Out) (run C w B) (fun _ => none) true).toReal := chance_on ..
theorem fixed_eq (w : Bool) (B : Chain.Inner) : fixed g (run C w B) true =
    avg (unif Mat) fun A => avg keyLaw fun s => worth g C w (B A) (s, .start A (image A s)) := by
  rw [run, play, fixed_bind', bind_true, opener, fixed_bind', fixed_sample', avg_bind']
  refine congrArg _ (funext fun A => ?_)
  rw [fixed_bind', fixed_sample', avg_bind']
  exact congrArg _ (funext fun s => (avg_pure _ _).trans (fixed_run ..))
theorem tilted_real (TG : 1 ≤ L.s0 ∧ 1 ≤ L.σ ∧ 0 ≤ L.eps ∧ Family.Holds L.s0 L.σ L.eps) {x y : ℝ≥0∞} (hy : y ≠ ⊤) (h : x ≤ tilted C L y) :
    x.toReal ≤ (L.s0 ^ min (2 * C.blocks) C.opens * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * y.toReal ^ (511 / 512 : ℝ) +
      (min (2 * C.blocks) C.opens : ℕ) * L.eps := by
  have c : 0 ≤ L.s0 ^ min (2 * C.blocks) C.opens * L.σ ^ C.opens :=
    mul_nonneg (pow_nonneg (zero_le_one.trans TG.1) _) (pow_nonneg (zero_le_one.trans TG.2.1) _)
  have a : ENNReal.ofReal (L.s0 ^ min (2 * C.blocks) C.opens * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * y ^ (511 / 512 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hy)
  have b : ((min (2 * C.blocks) C.opens : ℕ) : ℝ≥0∞) * .ofReal L.eps ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a, b⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add a b, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal c, ENNReal.toReal_ofReal TG.2.2.1, ENNReal.toReal_natCast]
theorem lazy_tilted (tools : Tools) (G : Gates) (TG : 1 ≤ L.s0 ∧ 1 ≤ L.σ ∧ 0 ≤ L.eps ∧ Family.Holds L.s0 L.σ L.eps) (mixes : Mixes) (B : Chain.Inner) :
    lazy (fun _ : Bytes => unif Out) (run C true B) (fun _ => none) true ≤
      tilted C L (lazy (fun _ : Bytes => unif Out) (run C false B) (fun _ => none) true) := by
  have θ0 : (0 : ℝ) < 511 / 512 := by norm_num
  have θ1 : (511 / 512 : ℝ) ≤ 1 := by norm_num
  refine lazy_power θ0 θ1 _ fun g => ?_
  rw [fixed_eq, fixed_eq]
  exact avg_power tools θ0 θ1 _ fun A => avg_power tools θ0 θ1 _ fun s => worth_start g s A _ tools G TG mixes (B A)
theorem tilts (T : Tools) (G : Gates) : Tilts := fun C L B h0 h1 h2 h3 mixes => by
  have h := tilted_real ⟨h0, h1, h2, h3⟩ (PMF.apply_ne_top _ _) (lazy_tilted (C := C) T G ⟨h0, h1, h2, h3⟩ mixes B)
  rwa [← chance_eq, ← chance_eq] at h
end Moulin.Proof.Trees.Mix
end
