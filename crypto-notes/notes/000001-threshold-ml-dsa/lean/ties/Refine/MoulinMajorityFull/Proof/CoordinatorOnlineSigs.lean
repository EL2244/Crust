import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateCargo
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.SteerPure
open Common _root_.Rust MoulinMajority
open moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
theorem online_at {α β} {c : Result α} {f : α → Result β} {Q : β → Prop} (P : α → Prop) (h : c ⦃ a => P a ⦄) (u : ∀ a, P a → f a ⦃ b => Q b ⦄) :
    (c >>= f) ⦃ b => Q b ⦄ := spec_bind h u
open Refine.MoulinMajorityFull.Audit (Tab IsQ)
open Moulin.Engine (nth)
open Finset
namespace Sigs
theorem shift_eq (k : Fin 8192) : shift k = Chain.shiftOf k := funext fun p => by
  have := k.isLt
  have := p.isLt
  have e : ((k.val : ℕ) : ZMod 512) = ((k.val % 512 : ℕ) : ZMod 512) := (ZMod.natCast_mod _ _).symm
  rw [← Steer.modq_shiftInt, shift, Pi.add_apply, e, Steer.rot_apply _ (Nat.mod_lt _ (by decide)), Steer.rot_apply _ (show k.val / 512 < 512 by omega)]
  have a : p.divNat.val = p.val / 256 := rfl
  have b : p.modNat.val = p.val % 256 := rfl
  have at' (n) : (finProdFinEquiv (p.divNat, Fin.ofNat 256 n) : Fin (5 * 256)).val = n % 256 + 256 * (p.val / 256) := rfl
  have z : (0 : Fin (5 * 256)).val = 0 := rfl
  have y : (256 : Fin (5 * 256)).val = 256 := rfl
  simp only [Steer.laid, Steer.start, Pi.single_apply, Fin.ext_iff, at', b, z, y, modq, Steer.shiftInt]
  split_ifs <;> first | omega | simp
variable {X : Tables} {α β : Type}
def kept (X : Tables) (pk : PK) (m : Bytes) (s : Sig) : Option Bytes :=
  if #{i | s.h i} ≤ 55 ∧ Fips.Accepts X.H pk (Fips.muOf X.H pk m) s then some (sigEncode s) else none
def one (X : Tables) (D : RunState G) (p : ReadyBatch) (m : Bytes) (z : Vals) (x : ℕ × ℕ) : Option Bytes := match D.picks x.1, D.wt x.1 with
  | some y, some wt => kept X (p.key.pk p.A) m (Fips.hintedSig X.H (p.key.pk p.A) y.ct
      (fun k => (z (1280 * x.2 + k)).2 + D.zs x.1 k + Chain.shiftOf y.k k) (bucket (moved p.A wt y.k)))
  | _, _ => none
theorem each_some {f : α → Prg (Option β)} {g : α → Option β} {P : α → Point → Prop} : ∀ L : List α,
    (∀ x ∈ L, Computes X (f x) (g x) ∧ ∀ z l, P x z → z ∈ pointsAsked X (f x).run l) →
    Computes X (L.filterMapM f) (L.filterMap g) ∧ ∀ x ∈ L, ∀ z l, P x z → z ∈ pointsAsked X (L.filterMapM f).run l
  | [], _ => ⟨computes_pure _, nofun⟩
  | a :: L, h => by
    obtain ⟨c, q⟩ := each_some L fun x m => h x (List.mem_cons_of_mem _ m)
    obtain ⟨ca, qa⟩ := h a List.mem_cons_self
    rw [List.filterMapM_cons, List.filterMap_cons]
    refine ⟨ca.bind (by cases g a; exacts [c, c.bind (computes_pure _)]), fun x m z l u => ?_⟩
    rw [pointsAsked_prg_bind, ca l]
    rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_append_left _ (qa z l u)
    · refine List.mem_append_right _ ?_
      cases g a
      · exact q x m z l u
      · dsimp only; rw [pointsAsked_prg_bind]; exact List.mem_append_left _ (q x m z l u)
theorem verify_at (pk : PK) (m : Bytes) (s : Sig) : Computes X (verify (fun y => query (.ora (.h y))) pk m s) (Fips.Accepts X.H pk (Fips.muOf X.H pk m) s) ∧
    ∀ l, (.inl (.h s.ct) : Point) ∈ pointsAsked X (verify (M := Prg) (fun y => query (.ora (.h y))) pk m s).run l :=
  ⟨fun _ => rfl, fun _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
def tested (pk : PK) (m : Bytes) (s : Sig) : Prg (Option Bytes) := do
  let ok ← verify (fun y => query (.ora (.h y))) pk m s
  pure (if #{i | s.h i} ≤ 55 ∧ ok then some (sigEncode s) else none)
theorem attempt_at (pk : PK) (m : Bytes) (s : Sig) : Computes X (tested pk m s) (kept X pk m s) ∧
    ∀ l, (.inl (.h s.ct) : Point) ∈ pointsAsked X (tested pk m s).run l :=
  ⟨(verify_at _ _ _).1.bind (computes_pure _), fun l => by rw [tested, pointsAsked_prg_bind]; exact List.mem_append_left _ ((verify_at _ _ _).2 l)⟩
def hinted (p : ReadyBatch) (y : Pick) (wt : Digits) (z : Vec 5 Fq) : Sig :=
  let near := p.A.app z - scale y.c fun i => (((p.key.pk p.A).t1 i).val * 2 ^ 13 : Fq)
  ⟨y.ct, z, fun i => useHint false (near i) ≠ bucket (moved p.A wt y.k) i⟩
theorem hinted_eq (p : ReadyBatch) {y : Pick} (wt z) (h : y.c = sampleInBall (X.H y.ct)) :
    hinted p y wt z = Fips.hintedSig X.H (p.key.pk p.A) y.ct z (bucket (moved p.A wt y.k)) := by
  rw [hinted, Fips.hintedSig, Fips.nearOf, h]; rfl
def step (D : RunState G) (p : ReadyBatch) (m : Bytes) (z : Vals) (x : ℕ × ℕ) : Prg (Option Bytes) := match D.picks x.1, D.wt x.1 with
  | some y, some wt => tested (p.key.pk p.A) m (hinted p y wt fun k => (z (1280 * x.2 + k)).2 + D.zs x.1 k + shift y.k k)
  | _, _ => pure none
theorem step_at (D : RunState G) (p : ReadyBatch) (m : Bytes) (z : Vals) (x : ℕ × ℕ) (good : ∀ y ∈ D.picks x.1, y.c = sampleInBall (X.H y.ct)) :
    Computes X (step D p m z x) (one X D p m z x) ∧
      ∀ w l, (∃ y ∈ D.picks x.1, D.wt x.1 ≠ none ∧ w = .inl (.h y.ct)) → w ∈ pointsAsked X (step D p m z x).run l := by
  unfold step one
  generalize D.picks x.1 = a, D.wt x.1 = b at good ⊢
  rcases a with _ | y
  · exact ⟨computes_pure _, by simp⟩
  rcases b with _ | wt
  · exact ⟨computes_pure _, by simp⟩
  show Computes X (tested _ _ _) (kept _ _ _ _) ∧ ∀ w l, _ → w ∈ pointsAsked X (tested _ _ _).run l
  rw [← hinted_eq p wt _ (good y rfl), ← shift_eq]
  refine ⟨(attempt_at _ _ _).1, ?_⟩
  rintro _ l ⟨y', ⟨⟩, -, rfl⟩
  exact (attempt_at _ _ _).2 l
theorem signatures_at (D : RunState G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (z : Vals) (good : ∀ τ, ∀ y ∈ D.picks τ, y.c = sampleInBall (X.H y.ct)) :
    let live := ts.filter (D.picks · ≠ none); let taken := live.filter fun τ => (D.opened (live.idxOf τ)).1 = 1
    Computes X (D.signatures p ts m z) (taken.zipIdx.filterMap (one X D p m z)) ∧
      ∀ τ ∈ taken, ∀ y ∈ D.picks τ, D.wt τ ≠ none → ∀ l, (.inl (.h y.ct) : Point) ∈ pointsAsked X (D.signatures p ts m z).run l := by
  intro live taken
  refine And.imp_right (fun h τ mt y my wt l => ?_) (each_some (X := X) (f := step D p m z) (g := one X D p m z)
    (P := fun x w => ∃ y ∈ D.picks x.1, D.wt x.1 ≠ none ∧ w = .inl (.h y.ct)) taken.zipIdx fun x _ => step_at D p m z x (good x.1))
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mt
  exact h (taken[n], n) (List.mem_zipIdx_iff_getElem?.2 (by simp [hn])) _ l ⟨y, my, wt, rfl⟩
end Sigs
variable [X : MoulinMajority.Rust.Ext]
theorem last_rows (hc : QuorumFits c t) (held : Slice (alloc.vec.Vec U8)) {e : Party G → Bytes} {count} (eh : owned held.val = t.partyList.map e)
    (len : ∀ j ∈ t.partyList, (e j).length = Form.size [(true, count)]) (few : count < 2 ^ 22) :
    carry_on_loop0 ⟨0#usize, held.len⟩ held (.new _) ⦃ r =>
      Goods fqLaws r.val ∧ r.val.map fqLaws.val = rowsOf halfQ t (fun j => MoulinMajority.unpack [(true, count)] (e j)) count ⦄ := by
  have n128 := Out.few hc
  have big := Out.wide hc.wide
  have hl : held.val.length = t.partyList.length := by simpa [owned] using congrArg List.length eh
  obtain ⟨b, hB, eb⟩ := sided_q.bits
  have w : width true ≤ 44 ∧ 0 < width true := by unfold width; simp
  have : count * width true ≤ 2 ^ 22 * 44 := Nat.mul_le_mul few.le w.1
  unfold carry_on_loop0
  refine Plan.span_loop _ (fun k (r : alloc.vec.Vec field.Fq) => Goods fqLaws r.val ∧ r.val.length = count * k ∧ r.val.map fqLaws.val =
    (t.partyList.take k).flatMap fun j => halfRow halfQ (MoulinMajority.unpack [(true, count)] (e j)) count) _ _ _ _ (by simp) ⟨by simp [Goods], by simp, by simp⟩ ?_ ?_
  · rintro k it it' r _ hk nx ⟨a1, a2, a3⟩
    have hk : k.val < t.partyList.length := by simpa [hl] using hk
    simp only [carry_on_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, ev⟩
    have ee : bytes v.val = e t.partyList[k.val] := by simpa [owned, ev, hl, hk] using congrArg (·[k.val]?) eh
    have hs : v.deref.val.length = Form.size [(true, count)] := by simpa [← ee, bytes] using len _ (List.getElem_mem hk)
    have : count * k.val ≤ 2 ^ 22 * 128 := Nat.mul_le_mul few.le (by omega)
    refine spec_bind (Bits.read_values_spec fqLaws hB (by omega) (by omega) v.deref (by rw [hs, Bits.size_one]; omega)) fun u ⟨gu, eu⟩ => ?_
    rw [eb, hs, Bits.count_of_size, sided_q.taken _ _ (by simpa [bytes] using hs), Plan.deref_val, ee] at eu
    have ul : u.val.length = count := by simpa [halfRow_length] using congrArg List.length eu
    refine spec_bind (Plan.extend_spec _ (fun _ => rfl) r u.deref (by simp [ul]; omega)) fun r' b1 => ?_
    rw [Plan.deref_val] at b1
    refine (spec_ok _).2 ⟨rfl, fun z m => (List.mem_append.1 (b1 ▸ m)).elim (a1 z) (gu z), ?_, ?_⟩
    · rw [b1, List.length_append, a2, ul, Nat.mul_succ]
    · rw [b1, List.map_append, a3, eu, List.take_succ_eq_append_getElem hk, List.flatMap_append]; simp
  · rintro it r nx ⟨a1, -, a3⟩
    simp only [carry_on_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨a1, by rw [a3, show held.len.val = t.partyList.length by simp [hl], List.take_length]; rfl⟩
theorem sign_loop (en : alloc.sync.Arc Entered) (mu : Array U8 64#usize) (acc : alloc.vec.Vec (pick.Pick × Attempt))
    (z : alloc.vec.Vec field.Fq) {zv : ℕ → Fq} (few : acc.val.length ≤ 32) (hz : Audit.Tab IsQ z.val (1280 * acc.val.length) zv) {g : ℕ → Option Bytes}
    (each : ∀ n (h : n < acc.val.length) (s : Slice field.Fq), Audit.Tab IsQ s.val 1280 (fun k => zv (1280 * n + k)) →
      signature en.val.key mu acc.val[n].1 acc.val[n].2.z.deref s ⦃ r => r.map (bytes ·.val) = g n ⦄) :
    carry_on_loop1 ⟨0#usize, acc.len⟩ en mu acc z (.new _) ⦃ r => owned r.val = (List.range acc.val.length).filterMap g ⦄ := by
  have zl := hz.1
  obtain ⟨w, L, ew⟩ := spec_imp_exists (show fips.LEN_L ⦃ r => r.val = 1280 ⦄ by unfold fips.LEN_L fips.L fips.N; step*)
  have big := Code.usize_big
  replace e1280 : ∀ a : ℕ, w.val * a = 1280 * a := fun a => by rw [ew]
  unfold carry_on_loop1
  refine Plan.span_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.val.length ≤ k ∧ owned r.val = (List.range k).filterMap g) _ _ _ _
    (by simp) ⟨by simp, by simp [owned]⟩ ?_ ?_
  · rintro k it it' r _ hk nx ⟨a1, a2⟩
    have hk : k.val < acc.val.length := by simpa using hk
    simp only [carry_on_loop1.body, nx, L, secret.Secret.Insts.CoreOpsDerefDeref.deref, plain, bind_tc_ok, uncurry_apply_pair]
    have := e1280 k.val; have := e1280 (k.val + 1)
    step as ⟨i2, e2⟩
    rw [if_pos (by scalar_tac)]
    step as ⟨i4, e4⟩
    step as ⟨i6, e6⟩
    refine online_at (fun x : Usize => x.val = 1280 * (k.val + 1)) (by
      split_ifs with c
      · step*
      · have : z.len.val = z.val.length := rfl
        simp only [spec_ok]; scalar_tac) fun x ex => ?_
    step as ⟨pk, own, ep⟩
    step as ⟨i9, e9⟩
    step as ⟨s, es⟩
    have := each k.val hk s (by
      have := hz.slice (a := i9.val) (b := x.val) (by omega)
      rw [show x.val - i9.val = 1280 by omega, show i9.val = 1280 * k.val by omega] at this
      rwa [es, show i9.val = 1280 * k.val by omega])
    rw [← ep] at this
    refine spec_bind this fun o eo => ?_
    rw [List.range_succ, List.filterMap_append, ← a2]
    cases o with
    | none => exact (spec_ok _).2 ⟨rfl, a1.trans (Nat.le_succ _), by simp [← eo]⟩
    | some y =>
      step as ⟨r', er⟩
      exact ⟨by simp only [er, List.length_append, List.length_singleton]; scalar_tac, by simp [er, ← eo, owned]⟩
  · rintro it r nx ⟨-, a2⟩
    simp only [carry_on_loop1.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simpa using a2
end Refine.MoulinMajorityFull.Coordinator
