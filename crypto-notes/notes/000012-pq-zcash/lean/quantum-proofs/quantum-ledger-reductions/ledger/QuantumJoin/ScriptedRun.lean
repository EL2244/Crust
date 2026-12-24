import QuantumJoin.HistoryChain
import QuantumJoin.EndToEnd
import QuantumEngine.VanishingGaps
import QuantumEngine.ZidChainSeals
/-! A run on two entries, of at most n + 4: any program, then a classical prover that asks both oracles. Any hashes, any wallet proof. -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace LedgerJoin
open QuantumRewinding QueryEngine
/-- The first entry; the second, picked from the state of a program and the first history digest; and the prover's
messages and paths for a transaction. Messages read the lower coins and one further cell. -/
structure Script (W Y Bl Fo Ms V : Type) (n ℓ lb : ℕ) where
  y0 : Y
  fo : Bl → Fo
  first : Bl
  pick : W → Y → Bl
  msg : Fin (n + 4) → Fo → V → (ℕ → V) → ℕ → Ms
  loc : ∀ a y v ρ ρ' i, (∀ j < i, ρ j = ρ' j) → msg a y v ρ i = msg a y v ρ' i
  path : Fo → Fin ℓ → Fin (lb + 1) → Ms
/-- The grinding bits of a toy run. -/
class Grind where
  bits : ℕ → ℕ
  le : ∀ i, bits i ≤ 32
def at' {α : Type} [Nonempty α] {n : ℕ} (f : Fin n → Option α) (k : ℕ) : α :=
  if h : k < n then (f ⟨k, h⟩).getD (Classical.arbitrary _) else Classical.arbitrary _
theorem at_cut {α : Type} [Nonempty α] {n} (f : Fin n → Option α) {k s} (h : k < s) : at' (cutT s f) k = at' f k := by
  simp only [at', cutT, if_pos h]
/-- The oracle of names serves the history chain alone. -/
def chain4 (n : ℕ) (Y Bl : Type) : ZidChain (fun x : Fin (n + 4) × Y × Bl => x.1.1) Y Bl (n + 4) :=
  ⟨fun a y b => (a, y, b), (·.2), fun _ _ _ => rfl, id, Function.injective_id, fun _ _ _ => rfl⟩
namespace Script
variable {W Y Bl Fo Ty Inst Lab Ms Dg Lk K Rs Wit : Type} {k r ℓ t lb Γ n : ℕ} [Fintype W] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Bl] [DecidableEq Bl] [LinearOrder (Fin (n + 4) × Y × Bl)] [Fintype Fo] [Fintype Lab] [Fintype Ms] [Fintype Dg] [Fintype Lk]
  [DecidableEq (Pnt (Fin (n + 4) × Y × Fo) Dg Lk Unit r)] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
  [Nonempty Rs] (P : Script W Y Bl Fo Ms (Vl K k Rs) n ℓ lb) (A : Wallet Ty Inst Ms Dg Lk (Vl K k Rs) Wit r ℓ t) (hd : Ms → Dg)
variable (W Y K k Rs r) in
abbrev Ws := W × Tape Y (Vl K k Rs) (2 * r + 3)
def zs (w : Ws W Y K Rs k r) : ℕ → Y
  | 0 => P.y0
  | j + 1 => at' w.2.2 j
def bl (w : Ws W Y K Rs k r) (a : Fin (n + 4)) : Bl := if a = 0 then P.first else P.pick w.1 (at' w.2.2 0)
def coins (w : Ws W Y K Rs k r) (a i : ℕ) : Vl K k Rs := at' w.2.1 (1 + (r + 1) * a + i)
def body (w : Ws W Y K Rs k r) (a : Fin (n + 4)) (y : Fo) : Body Ms (Fin ℓ) (lb + 1) := ⟨P.msg a y (at' w.2.1 0) (coins w a), P.path y⟩
def rc (w : Ws W Y K Rs k r) (a : Fin (n + 4)) : Form (Fin (n + 4) × Y × Fo) Dg Lk r :=
  ⟨(a, P.zs w a, P.fo (P.bl w a)), fun i => hd ((P.body w a (P.fo (P.bl w a))).msg i), fun i => A.link (coins w a i), r + 1⟩
def bd (z : Pnt (Fin (n + 4) × Y × Fo) Dg Lk Unit r) (w : Ws W Y K Rs k r) : Body Ms (Fin ℓ) (lb + 1) :=
  z.elim (fun x => P.body w x.1.1 x.1.2.2) fun _ => P.body w 0 (P.fo P.first)
/-- Step 0 asks the further cell and the first digest; the other steps ask the coins and the second digest. -/
abbrev rp : Replay W (Fin (n + 4) × Y × Bl) Y (Pnt (Fin (n + 4) × Y × Fo) Dg Lk Unit r) (Vl K k Rs) where
  m := 2 * r + 3
  ca s w τ := if s = 0 then .inr () else if s < r + 2 then A.point Unit (P.rc A hd (w, τ) 0) (s - 1)
    else A.point Unit (P.rc A hd (w, τ) 1) (s - (r + 2))
  na s w τ := if s = 0 then (0, P.y0, P.first) else (1, P.zs (w, τ) 1, P.bl (w, τ) 1)
variable (𝒯 : Two W (Fin (n + 4) × Y × Bl) Y (Pnt (Fin (n + 4) × Y × Fo) Dg Lk Unit r) (Vl K k Rs))
/-- Any program, then the prover. -/
abbrev run := (P.rp A hd).after 𝒯
theorem pt_loc {w w' : Ws W Y K Rs k r} {a : Fin (n + 4)} (i) (z : P.zs w a = P.zs w' a) (b : P.bl w a = P.bl w' a) (v : at' w.2.1 0 = at' w'.2.1 0)
    (h : ∀ j < i, coins w a j = coins w' a j) : A.point Unit (P.rc A hd w a) i = A.point Unit (P.rc A hd w' a) i := by
  simp only [Wallet.point, Fmt.point, Fmt.mk', rc, body, z, b, v]
  congr 4
  · funext j; split_ifs with c; exacts [by rw [P.loc _ _ _ _ _ j fun k hk => h k (by omega)], rfl]
  · split_ifs with c; exacts [rfl, by rw [h _ (by omega)]]
/-- What the tape holds after the run. -/
theorem tape (H g) {w : Ws W Y K Rs k r} (hw : w.2 = (P.rp A hd).run H g w.1) : at' w.2.1 0 = g (.inr ()) ∧
    P.zs w 1 = H (0, P.y0, P.first) ∧ ∀ a : Fin (n + 4), a.1 < 2 → (∀ i ≤ r, g (A.point Unit (P.rc A hd w a) i) = coins w a i) ∧
    (P.rp A hd).log w (a, P.zs w a, P.bl w a) = some (P.zs w (a + 1)) := by
  have c : ∀ j < 2 * r + 3, at' w.2.1 j = g ((P.rp A hd).cad j w) ∧ at' w.2.2 j = H ((P.rp A hd).nad j w) := fun j hj => by
    have := (P.rp A hd).run_spec H g w.1 ⟨j, hj⟩
    rw [← hw] at this; simp only [at', dif_pos hj, this.1, this.2, Option.getD_some, and_self]
  have z : ∀ s s' (a : Fin (n + 4)), 0 < s → a.1 < 2 → P.zs (w.1, cutT s' w.2.1, cutT s w.2.2) a = P.zs w a := fun s s' a hs ha => by
    rcases a with ⟨_ | _ | _, _⟩
    exacts [rfl, at_cut _ hs, absurd ha (by simp)]
  have z1 : ∀ s s' (a : Fin (n + 4)), 0 < s → P.bl (w.1, cutT s' w.2.1, cutT s w.2.2) a = P.bl w a := fun s s' a hs => by
    simp only [bl, at_cut _ hs]
  have n : ∀ a : Fin (n + 4), a.1 < 2 → (P.rp A hd).nad a w = (a, P.zs w a, P.bl w a) := fun a ha => by
    rcases a with ⟨_ | _ | _, _⟩
    exacts [rfl, by rw [← z 1 2 _ one_pos ha, ← z1 1 2 _ one_pos]; rfl, absurd ha (by simp)]
  refine ⟨(c 0 (by omega)).1, (c 0 (by omega)).2, fun a ha => ⟨fun i hi => ?_, ?_⟩⟩
  · have l : 1 + (r + 1) * a + i < 2 * r + 3 := by nlinarith
    have p : 0 < 1 + (r + 1) * a + i := by omega
    rw [coins, (c _ l).1, P.pt_loc A hd (w' := (w.1, cutT (1 + (r + 1) * a + i) w.2.1, cutT (1 + (r + 1) * a + i) w.2.2)) i
      (z _ _ a p ha).symm (z1 _ _ a p).symm (at_cut _ p).symm fun j hj => (at_cut w.2.1 (Nat.add_lt_add_left hj _)).symm, Replay.cad]
    rcases a with ⟨_ | _ | _, _⟩
    · simp (disch := omega) only [if_neg, if_pos]; congr 2; omega
    · simp (disch := omega) only [if_neg, if_pos]; congr 2; omega
    · exact absurd ha (by simp)
  · rw [← n a ha, zs, (c a (by omega)).2, show w = (w.1, (P.rp A hd).run H g w.1) from Prod.ext rfl hw, Replay.log_run,
      if_pos ⟨⟨a, show a.1 < 2 * r + 3 by omega⟩, rfl⟩]
theorem two {α : Type} {f : Fin (n + 4) → α} {x} (h : x ∈ [f 0, f 1]) : ∃ a : Fin (n + 4), a.1 < 2 ∧ x = f a := by
  rcases List.mem_pair.1 h with rfl | rfl
  exacts [⟨0, two_pos, rfl⟩, ⟨1, one_lt_two, rfl⟩]
/-- The grinding bits of the coins on the tape are zero. -/
def Ground (w : Ws W Y K Rs k r) : Prop := ∀ a < 2, ∀ i ≤ r, coins w a i ∈ A.ok i
theorem listed (H g) {w : Ws W Y K Rs k r} (hw : w.2 = (P.rp A hd).run H g w.1) (z : Ground A w) :
    A.Listed (n + 4) [P.rc A hd w 0, P.rc A hd w 1] g ∧ (chain4 n Y Bl).Logged ((P.rp A hd).log w) [P.bl w 0, P.bl w 1] (P.zs w) := by
  obtain ⟨-, -, t⟩ := P.tape A hd H g hw
  refine ⟨⟨by simp, by simp [Wallet.point, Fmt.point, Fmt.mk', rc], fun f hf => ?_⟩, fun j b h => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := two hf
    exact ⟨rfl, fun i hi => by rw [(t a ha).1 i hi]; exact ⟨z a ha i hi, rfl⟩⟩
  · rcases j with ⟨_ | _ | j, _⟩ <;> cases h
    exacts [(t 0 two_pos).2, (t 1 one_lt_two).2]
theorem real_norm (H g) : ∑ w, ‖𝒯.real H g w‖ ^ 2 = 1 := by
  have n : ∀ D t, ∑ w, ‖𝒯.vec D g t w‖ ^ 2 = 1 := fun D t => by
    induction t with
    | zero => exact (uni_norm (𝒯.uv 0) _).trans 𝒯.unit
    | succ t ih => rw [Two.vec, uni_norm (𝒯.uv _), uni_norm (𝒯.un _ _), uni_norm (𝒯.uo _ _), ih]
  exact n _ _
theorem pr_zero {p} (h : ∀ H g w, ¬ p (w, (P.rp A hd).run H g w) g) : (P.run A hd 𝒯).Pr p = 0 := by
  rw [Replay.pr_eq]; simp [h]
theorem pr_one {p} (h : ∀ H g w, p (w, (P.rp A hd).run H g w) g) : (P.run A hd 𝒯).Pr p = 1 := by
  rw [Replay.pr_eq, div_eq_one_iff_eq (by positivity)]; simp [h, real_norm]
theorem pr_pos {p} (H g) (h : ∀ w, p (w, (P.rp A hd).run H g w) g) : 0 < (P.run A hd 𝒯).Pr p := by
  rw [Replay.pr_eq]
  exact div_pos (sum_pos' (fun _ _ => by positivity) ⟨H, mem_univ _, sum_pos' (fun _ _ => by positivity)
    ⟨g, mem_univ _, by simp [h, real_norm]⟩⟩) (by positivity)
/-- The budget after q steps with at most one coin query each. -/
def β (r q : ℕ) (n : ℕ := 0) : Bg := ⟨q, q * 1, 0 + (2 * r + 3), q * 1 + (2 * r + 3), q + (2 * r + 3), ((n + 4) * (r + 1) : ℕ), 1, 1,
  by positivity, one_pos, by simp, one_pos.le⟩
def fl : (P.run A hd 𝒯).Fl (β r 𝒯.q n).d := (P.rp A hd).fl 𝒯.plainFl
theorem bud (h : ∀ t w, (𝒯.asks t w).card ≤ 1) : Compiled.Bud (n + 4) (P.fl A hd 𝒯) :=
  ⟨le_rfl, (P.rp A hd).bud (𝒯.plain_bud _ h), le_rfl, le_rfl⟩
variable {A hd} {S : Compiled (Ws W Y K Rs k r) (fun x : Fin (n + 4) × Y × Bl => x.1.1) Y (Fin (n + 4) × Y × Fo) Unit A Lab (n + 4) Γ lb}
  (fs : ∀ w, S.fs w = [P.rc A hd w 0, P.rc A hd w 1]) (hb : ∀ z b, S.bd z b = P.bd z b.1.1)
include fs
/-- A selected point is the first point of one of the two entries. -/
theorem sel {z Z b} (s : S.data.Sel z Z b) : ∃ a : Fin (n + 4), a.1 < 2 ∧ (∀ i, S.data.pt z i b.1 = A.point Unit (P.rc A hd b.1.1 a) i) ∧
    z = A.point Unit (P.rc A hd b.1.1 a) 0 := by
  obtain ⟨⟨f, l, -⟩, -⟩ := s
  obtain ⟨j, h⟩ := l.2.1
  obtain ⟨a, ha, rfl⟩ := two (fs _ ▸ List.mem_of_getElem? h)
  exact ⟨a, ha, l.pt_eq, l.2.2.1.symm⟩
include hb
omit fs in
theorem one_val (z b b') : S.data.val z b = S.data.val z b' := by
  show (S.bd z b).path = (S.bd z b').path
  rw [hb, hb]; cases z <;> rfl
/-- The entry games have gap 0, whatever the hashes are. -/
theorem entry_zero (T : Std S.data) (O : Ops S.data) (ft : O.FT = T.ops.FT) (d : ∀ z, (T.f z).Diag) (cm) :
    AdvIn (fun _ : Unit => 1) (fun _ => ⟨S.data, O, (P.run A hd 𝒯).comp.φ⟩) cm (r + 1) (n + 4) 0 0 := by
  have h := S.hyp
  refine advIn_zero' _ (M := fun _ => S.data) (fun _ => T) _ (fun _ => ft) _ (fun _ => d) (by norm_num)
    (fun _ z _ g => z.elim (fun x => P.msg x.1.1 x.1.2.2 (g (.inr ())) fun j => if j < Fmt.lvl z then g (S.data.low z g j) else g (.inr ()))
      fun _ _ => A.m0) (fun _ z Z g v => ?_) fun _ i z Z b n k j hj => ?_
  · cases z
    · simp only [Sum.elim_inl]
      rw [Function.update_of_ne Sum.inr_ne_inl]
      exact congrArg (P.msg _ _ _) (funext fun j => ite_congr rfl (fun c => h.low_upd _ g v j c) fun _ => rfl)
    · rfl
  · obtain ⟨H, n⟩ := (P.run A hd 𝒯).comp_supp n
    obtain ⟨m, -, t⟩ := P.tape A hd H b.2 (w := b.1.1) ((P.rp A hd).supp _ n).1
    obtain ⟨rfl, ⟨s, sh⟩, -⟩ := k
    obtain ⟨a, ha, p, e⟩ := P.sel fs s
    obtain ⟨lt, on⟩ := h.only _ _ _ s sh
    have lw := h.low_pt s lt
    rw [on] at lw
    have lt : Fmt.lvl z < r + 1 := lt
    have hj : j ≤ Fmt.lvl z := hj
    refine (congrArg (·.msg j) ((hb _ _).trans (congrArg (P.bd · _) e))).trans ?_
    refine Eq.trans ?_ (congrArg (fun y : Pnt _ _ _ _ _ => y.elim (fun x => P.msg x.1.1 x.1.2.2 (b.2 (.inr ())) _) (fun _ _ => A.m0) j)
      ((p _).symm.trans on))
    show P.msg a _ _ _ j = P.msg a _ _ _ j
    rw [m]
    exact P.loc _ _ _ _ _ j fun k hk => Eq.symm ((if_pos (hk.trans_le hj)).trans (by
      rw [lw k (hk.trans_le hj), p, (t a ha).1 k (by omega)]; rfl))
end Script
end LedgerJoin
