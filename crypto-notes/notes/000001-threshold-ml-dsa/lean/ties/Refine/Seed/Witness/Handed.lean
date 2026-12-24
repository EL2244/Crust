import Refine.Seed.Witness.Rounds
import Refine.Seed.Witness.Returns

/-! # An honest session hands an honest batch its tables and carries -/

noncomputable section
namespace Refine.Seed.Witness.Keyed

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Batch Refine.Seed.Batch.Proof Classical Finset
open _root_.Seed.Phase (Low Member Step Slot colAt view context)
open _root_.Refine.Seed.Session (rising parties present following packF unpackF words octets numbers)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came round new finish tells reads_back
  one_plan plan_fits one_to_one stops claim
open Goes (stepAt)
attribute [local irreducible] rising
open _root_.Seed (through)
open _root_.Seed.Uq (Poly)

section Code
variable [varve.Ext] (st : setup.Setup)
/-- Each member of the session finishes with its table in tb and its carry in cs. -/
def Hands (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) (tb : ℕ → table.Table) (cs : ℕ → session.Carry) : Prop :=
  ∀ j, Of st j → ∃ d x r', log.deliver bs j = ok d ∧ session.Member.finish (r j.val) st d.slice = ok (.Ok x, r') ∧
    x.table = tb j.val ∧ x.carry = some (cs j.val)
end Code

variable (H : Session.Calls) (st : setup.Setup) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize)
/-- The points at j of the tails of row v. -/
def tailAt (j : F) (v : Session.Rows st) : (Session.model st).Tail v :=
  (through (Session.low st.t.val (party st)) (fun i => (Honest.point (Session.plan H st st.n.val) (es H st id fresh) i j).1) 0 v).1.2
/-- What the honest session gives its first batch. -/
def given : Given where
  γ := let t := Honest.final (Session.plan H st st.n.val) (es H st id fresh); ⟨(Session.plan H st st.n.val).root t, t.run.1⟩
  batch := 1
  seed j := Session.phaseSeed H st (π H st id fresh j)
  tails j := (Session.rows st).flatMap fun v => List.ofFn (tailAt H st id fresh j v)

variable {H st id fresh}
theorem poly_flat {V : Type} {n : V → ℕ} {d : ℕ} {g : F → (v : V) → Fin (n v) → F} (h : ∀ v, Poly d (g · v)) :
    ∀ (l : List V) (i : ℕ), Poly d fun j => (l.flatMap fun v => List.ofFn (g j v)).getD i 0
  | [], _ => Honest.poly_zero
  | v :: l, i => by
    simp only [List.flatMap_cons]
    by_cases c : i < n v
    · convert Honest.poly_at (h v) ⟨i, c⟩ using 2 with j
      rw [List.getD_append _ _ _ _ (by simpa using c), List.getD_eq_getElem _ _ (by simpa using c), List.getElem_ofFn]
    · convert poly_flat h l (i - n v) using 2 with j
      rw [List.getD_append_right _ _ _ _ (by simpa using c), List.length_ofFn]

variable (hs : SetupOk st)
include hs
theorem tails_low (B : Calls) : Low st.f.val (goes B st (given H st id fresh)).T := by
  refine _root_.Seed.Phase.low_pi fun i => poly_flat (fun v => ?_) _ i.val
  have hf := Witness.fits (H := H) (o := owns id) (sd := seeds H st id fresh) hs
  exact ((((Poly.sum _ fun k hk => ((Honest.poly_point hf (hf.low hk)).map (LinearMap.fst F _ _)).smul _).map
    (LinearMap.proj v)).map (LinearMap.fst F _ _)).map (LinearMap.snd F _ _) :)
theorem tails_length (j : F) : ((given H st id fresh).tails j).length = keys st * 205 := by
  have a := Params.rows_total hs (g := fun v => List.replicate 21 0 ++ List.ofFn (tailAt H st id fresh j v)) (a := 0) (b := 1)
    fun v => by
      have := pad_ge st.plan (v.val + 1)
      rw [List.length_append, List.length_replicate, List.length_ofFn]
      show 21 + (padLen st.plan (v.val + 1) - 21) = _; omega
  have b := pairsLen_eq st
  rw [(Refine.Seed.Proof.layout _ hs.2.2.2.2).2.2.2.2.2.2] at b
  show List.length (List.flatMap _ _) = _
  rw [List.length_flatMap] at a ⊢
  simp only [List.length_append, List.length_replicate, List.sum_map_add, List.map_const', List.sum_replicate,
    smul_eq_mul, rows_length hs.2.2.2.2] at a
  show (List.map (fun v => (List.ofFn (tailAt H st id fresh j v)).length) _).sum = st.plan.count.val * 205
  omega
omit hs in
theorem carry_eq {j : F} (hj : j ∈ party st) (hs : SetupOk st) :
    _root_.Seed.Session.carry (Session.planOf H st (π H st id fresh j) (Witness.σ H st id fresh 8 j))
      (Session.env H st (π H st id fresh j)) (Witness.σ H st id fresh 8 j) = some (tailAt H st id fresh j) := by
  rw [_root_.Seed.Session.carry, ← env_eq, if_pos ⟨rfl, Honest.whole_of _ rfl rfl⟩]
  refine congrArg some (funext fun v => ?_)
  rw [_root_.Seed.Session.column, Honest.dealers_of j _ rfl, tailAt]
  refine congrArg (fun z : _root_.Seed.Session.Pairs (Session.model st) => (z v).1.2)
    (_root_.Seed.Uq.through_congr (fun i hi => ?_) 0)
  rw [Honest.share_of (Witness.σ H st id fresh 8 j) rfl ((card_low (sizes hs).2.1).1 hi)]; rfl

/-- The calls of the batch that may fail by chance do not: ML-KEM decapsulates each ciphertext of the dealings to its
key, a view gets a key, and ML-DSA makes the 10n signatures. -/
def Lucky (B : Calls) (st : setup.Setup) (id : ℕ → setup.Identity) (G : Given) : Prop :=
  (goes B st G).Exact ∧ ranks (goes B st G).y ≠ [] ∧
    ∀ j ∈ party st, ∀ a ∈ signer B st (proc G j), ∀ k < 10, (replyAt B st G id a k j).isSome

variable [varve_keys.Ext] {B : Calls} {sn : F → ext.SigningKey} {vk : F → List ℕ} {r : ℕ → session.Member}
  {bs : Slice (alloc.vec.Vec U8)}

/-- The end of a smooth session with keyed views starts a smooth batch. -/
theorem handed_on (hH : CallsAre B) (hr : Ready B st) (hk : keys st ≠ 0)
    (hC : ∀ s, ∀ y ∈ B.S.phasePair s, ∃ v ∈ B.S.phaseKey y.2, ∀ c m r, ∀ σ ∈ B.S.sign y.1 c m r, B.S.verify v c m σ)
    (h : Witness.Smooth B.S st id fresh sn vk) (g : Witness.Stage B.S st id fresh sn 8 r bs)
    (hl : Lucky B st id (given B.S st id fresh)) :
    ∃ tb cs sg, Hands st r bs tb cs ∧ Smooth B st (given B.S st id fresh) id tb cs sg := by
  have hn := hs.2.1
  have own : ∀ j ∈ party st, ∃ x c, (r j.val).table = some x ∧ (r j.val).carry = some c ∧
      Session.TableIs B.S (Honest.final (Session.plan B.S st st.n.val) (es B.S st id fresh)) x ∧
      Session.CarryIs B.S st (π B.S st id fresh j) (Witness.σ B.S st id fresh 8 j) c := fun j hj => by
    obtain ⟨a, x, hx, b⟩ := (g.holds j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [if_pos ⟨by rw [number_at]; decide, hk⟩] at a
    obtain ⟨c, hc, a⟩ := a
    exact ⟨x, c, hx, hc, b, a⟩
  have pair : ∀ j ∈ party st, ∃ b v, B.S.phasePair (B.S.drawKey ((given B.S st id fresh).seed j) j.val (dig st.sid) 6 0) = some b ∧
      B.S.phaseKey (((vk j).drop 2592).take 2592) = some v ∧ ∀ c m r, ∀ σ ∈ B.S.sign b.1 c m r, B.S.verify v c m σ := fun j hj => by
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 (h.keys j hj)
    rw [if_neg hk] at e
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨v, hv, z⟩ := hC _ b hb
    refine ⟨b, v, hb, ?_, z⟩
    rw [← (Prod.mk.inj e).2, List.drop_left' (h.laws.2.2.1 _ a ha), List.take_of_length_le (h.laws.2.2.1 _ b hb).le]
    exact hv
  have one : (1 : F) ∈ party st := (mem_committee hn).2 (by have := hs.1; exact ⟨le_rfl, by show 1 ≤ _; omega⟩)
  obtain ⟨x₀, c₀, -⟩ := own 1 one
  obtain ⟨b₀, v₀, -⟩ := pair 1 one
  have := Nonempty.intro x₀
  have := Nonempty.intro c₀
  have := Nonempty.intro b₀
  have := Nonempty.intro v₀
  choose! tb cs hc using own
  choose! b v hb using pair
  have sub : (Honest.final (Session.plan B.S st st.n.val) (es B.S st id fresh)).dealers ⊆ party st ∧
      (Honest.final (Session.plan B.S st st.n.val) (es B.S st id fresh)).listed ⊆ party st := ⟨dom_sub _, dom_sub _⟩
  have ring : ∀ j ∈ party st, words (cs j).keys.parties = (rising (party st)).map ZMod.val ∧
      (cs j).keys.keys.val = (rising (party st)).map v := fun j hj => by
    obtain ⟨r1, r2⟩ := (hc j hj).2.2.2.2.2.2.2.1
    rw [members_at (by omega), present_total _ _ v fun a ha => by
      rw [Honest.joins_at, if_neg (by omega), Honest.joins, Honest.all_pos _ (mem_rising.1 ha), Option.bind_some,
        (vk_eq hs h (mem_rising.1 ha)).1]
      exact (hb a (mem_rising.1 ha)).2.1, List.map_map] at r1 r2
    exact ⟨r1, r2⟩
  have sig : ∀ j ∈ party st, signer B st (proc (given B.S st id fresh) j) = some (b j).1 := fun j hj =>
    congrArg (Option.map _) (hb j hj).1
  refine ⟨fun a => tb a, fun a => cs a, fun j => (b j).1, fun j hj => ?_, hr, ⟨le_rfl, Nat.le_add_left ..⟩, hk, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j _ e => hk (by have := tails_length (H := B.S) (id := id) (fresh := fresh) hs j; rw [e] at this; simp at this; exact this),
    tails_low hs B, sig, fun j hj => ⟨(h.ready j hj).2.2.2.2.2.2.2.2, h.lasting j hj⟩, fun i hi j hj c m x s a => ?_, hl.1, hl.2.1,
    fun k hk j hj => hl.2.2 j hj _ (sig j hj) k hk⟩
  · obtain ⟨p, e⟩ := of_pt hs hj
    obtain ⟨_, z⟩ := g.done hs h hH.1
    obtain ⟨d, x, r', e1, e2, -⟩ := z j hj
    have := post (Session.Proof.finish B.S st _ _ _ _ d.slice hH.1 (h.ready _ p) (g.reached _ p) (g.holds _ p)) (e ▸ e2)
    rw [show (Witness.σ B.S st id fresh 8 (pt j)).table = some (Honest.final _ _) from rfl] at this
    dsimp only at this
    split at this
    · cases this
    split at this
    · cases this
    obtain ⟨y, ey, t1, t2, -⟩ := this
    obtain rfl : x = y := by cases ey; rfl
    exact ⟨d, x, r', e1, e2, Option.some.inj (t1.trans (hc _ p).1), t2.trans (hc _ p).2.1⟩
  all_goals simp only [cast_val]
  · obtain ⟨-, -, -, -, c1, -, -, -, c2⟩ := hc j hj
    rw [if_pos (by rw [number_at]; decide), carry_eq hj hs] at c2
    obtain ⟨_, f⟩ := handed B.S st _ _ _ hs h.laws (g.reached j hj) (hc j hj).2.2.2
    exact ⟨c1, c2, .inr (tails_length hs j), f.2.2.2⟩
  · obtain ⟨-, -, -, c0, -, c1, c2, -⟩ := hc j hj
    refine ⟨c1, ?_, c0.2, fun i hi => (ring j hj).1 ▸ List.mem_map_of_mem (mem_rising.2 hi)⟩
    rw [members_at (by omega), sdiff_self, show numbers ⊥ = [] from congrArg _ rising_empty, ite_self] at c2
    exact List.map_eq_nil_iff.1 c2
  · have t := (hc j hj).2.2.1
    exact ⟨root_is hH.1 hs st.n.val t sub.1 sub.2, dig_inj (congrArg (·.1) t.1), congrArg (·.2.1) t.1⟩
  · rw [lookup (ring j hj).1 (ring j hj).2 (mem_rising.2 hi)]
    exact (hb i hi).2.2 c m x s a

end Refine.Seed.Witness.Keyed
