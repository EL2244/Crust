import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundHand
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundMsg
import Refine.MoulinMajorityFull.Proof.CoordinatorOut
open Common _root_.Rust MoulinMajority
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {P : Slice (alloc.vec.Vec U8)} {pv : Party G → Bytes} {q : List Bytes}

def comOf (f : MoulinMajority.Field G) (q : List Bytes) : Bytes := match f with | .nonces | .list _ | .echo .. => q.headD [] | _ => []
def heldOf (f : MoulinMajority.Field G) (q : List Bytes) : Bytes := match f with | .batched .. => q.headD [] | _ => []
def ownOf (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) (i j : Party G) (q : List Bytes) : Bytes := let k := (f.targets t i).idxOf j
  match f with
  | .deal _ => q.getD k [] | .echo .. => q.getD (k + 1) []
  | .batched _ x => MoulinMajority.pack (f.piece t).1 (codeword t.f (MoulinMajority.unpack [x] (q.headD [])) (G.point j)) ++ q.getD (k + 1) [] | _ => []
def Handed : MoulinMajority.Field G → Prop | .nonces | .list _ | .echo .. | .deal _ | .batched .. => True | _ => False
theorem flatMap_le {ι : Type} {g : ι → Bytes} {B : ℕ} : ∀ {L : List ι}, (∀ x ∈ L, (g x).length ≤ B) → (L.flatMap g).length ≤ L.length * B
  | [], _ => by simp
  | x :: L, h => by
    have := flatMap_le (L := L) fun y m => h y (List.mem_cons_of_mem _ m)
    have := h x List.mem_cons_self
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem getD_le (q : List Bytes) (k : ℕ) : (q.getD k []).length ≤ q.flatten.length := by
  rw [List.getD_eq_getElem?_getD]
  cases e : q[k]? with
  | none => simp
  | some y => exact (List.sublist_flatten_of_mem (List.mem_of_getElem? e)).length_le
theorem headD_le (q : List Bytes) : (q.headD []).length ≤ q.flatten.length := by cases q <;> simp
theorem spread_small {w x} (e : Stands t n kept fl (.batched w x)) : x.2 < 2 ^ 22 ∧ Form.size [(x.1, t.groups x.2)] ≤ 2 ^ 25 := by
  have := (vecs_at e.is.2.2.2.2.1 e.four).2.2.1 x (by simp)
  have u := size_le (x := [(x.1, t.groups x.2)]) fun y m => by rw [List.mem_singleton.1 m]; exact (per_le _ _).trans_lt this
  rw [List.length_singleton, Nat.one_mul] at u
  exact ⟨this, u⟩
theorem own_le (e : Stands t n kept fl f) (hq : q.flatten.length ≤ 2 ^ 34) : (ownOf t f i j q).length ≤ 2 ^ 35 := by
  have a := getD_le q ((f.targets t i).idxOf j)
  have b := getD_le q ((f.targets t i).idxOf j + 1)
  cases f <;> simp only [ownOf, List.length_nil, List.length_append, plen] <;> try omega
  have := (spread_small e).2; simp only [Field.piece]; omega
theorem tags_fill {T : List (Party G)} {ts : List Bytes} (h : List.Forall₂ Fills (T.map fun _ => ([], 32)) ts) :
    (∀ y ∈ ts, y.length = 32) ∧ ts.length = T.length ∧ ts.flatten.length = 32 * T.length := by
  induction T generalizing ts with
  | nil => cases h; simp
  | cons a T ih =>
    cases h with | cons u h =>
      obtain ⟨a1, a2, a3⟩ := ih h
      have := u.bytes
      exact ⟨List.forall_mem_cons.2 ⟨this, a1⟩, by simp [a2], by rw [List.flatten_cons, List.length_append, a3, this, List.length_cons]; omega⟩
theorem set_owned {E : alloc.vec.Vec (alloc.vec.Vec U8)} {k : Usize} (v : alloc.vec.Vec U8) : owned (E.set k v).val = (owned E.val).set k.val (bytes v.val) := by
  rw [alloc.vec.Vec.set_val_eq, owned, List.map_set]; rfl

variable [X : MoulinMajority.Rust.Ext]
theorem hand_one (h : QuorumFits c t) (st : Stands t n kept fl f) (hf : Handed f) {p} (hp : At t p i) (hi : i ∈ f.senders t)
    (w : List.Forall₂ Fills (sentForm (bareLink t n i) i f) q) {it it'} (en : Plan.nextOf it = ok (some p, it'))
    (E : alloc.vec.Vec (alloc.vec.Vec U8)) (hE : (owned E.val)[p.val]? = some q.flatten) (cm : alloc.vec.Vec U8) (hc : cm.val.length < 2 ^ 50)
    (e : owned P.val = t.partyList.map pv) (s : ∀ j, (pv j).length < 2 ^ 50) :
    hand_out_loop.body fl.kind fl.name fl._fill fl.entry fl.other_entry fl.from fl.to fl.packing fl.named c it E cm P ⦃ r => ∃ E' cm' P', r = cont (it', E', cm', P') ∧
      owned E'.val = (owned E.val).set p.val (heldOf f q) ∧ bytes cm'.val = bytes cm.val ++ comOf f q ∧
      owned P'.val = t.partyList.map fun j => pv j ++ if j ∈ f.targets t i then ownOf t f i j q else [] ⦄ := by
  have big := usize_wide h.wide
  have sm := form_small h st (at_mem hp) (by rintro m rfl; exact hf)
  rw [← fills_flat w] at sm
  have lt : p.val < E.val.length := by have := (List.getElem?_eq_some_iff.1 hE).1; simpa [owned] using this
  have v := st.is.2.2
  simp only [hand_out_loop.body, en, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index, core.mem.replace, route_of st.is]
  step as ⟨y, back, ey, eb⟩
  have hy : bytes y.val = q.flatten := by simpa [owned, ey, List.getElem?_eq_getElem lt] using hE
  have ly : y.val.length = q.flatten.length := by rw [← hy, bytes_length]
  step with Out.tags_in h st hp as ⟨tg, et⟩
  rw [form_on hi] at w
  have none' : (t.partyList.map fun j => pv j ++ if j ∈ ([] : List (Party G)) then ownOf t f i j q else []) = owned P.val := by simp [e]
  cases f <;> simp only [Handed, tagged, onForm, routeFor, hi, true_and, Bool.or_self, Bool.false_eq_true, or_self, if_false, or_true, true_or, if_true] at hf w et v ⊢
  case nonces | list =>
    obtain ⟨z, rfl⟩ : ∃ z, q = [z] := by cases w with | cons a b => cases b; exact ⟨_, rfl⟩
    step as ⟨bare, _⟩
    step with Plan.extend8 cm y.deref (by simp; omega) as ⟨cm', ec⟩
    exact ⟨_, _, _, rfl, by rw [eb, set_owned]; rfl, by simpa [ec, comOf] using hy, none'.symm⟩
  case deal b =>
    have pl : ∀ z ∈ q, z.length = (dealForm t b).size := fun z m => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
      simpa [Field.piece] using fills_length ((List.forall₂_iff_get.1 w).2 k (w.length_eq ▸ hk) hk)
    obtain ⟨n1, n4, n2, n3⟩ := vecs_at v.2.1 st.four
    have ds := size_le n2
    step as ⟨bare, _⟩
    step with Out.entry_of h st.formal hp as ⟨x, ex⟩
    rw [if_pos (show i ∈ t.dealers from hi)] at ex
    have fx : x.val.map formOf = (dealForm t b).map fun y => ([y], 0) := by
      rw [ex]; exact List.ext_getElem (by simp [n1]) fun k a d => by simpa using formOf_vec (n3 k (by simpa using a) (by simpa using d))
    step with Out.len h.wide x (fun u m => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ex ▸ m); exact .inl ⟨_, n3 k hk (by omega)⟩)
      (ex ▸ Short.mono st.four (by omega)) as ⟨z, ez⟩
    have ez : z.val = (dealForm t b).size := by rw [ez, fx]; simp [dealForm, Form.size]
    step with hand_spec h st hp hi y.deref z (by omega) (ps := q) (by simpa using hy) (ez ▸ pl) (by simpa using w.length_eq.symm) e s as ⟨P', eP⟩
    exact ⟨_, _, _, rfl, by rw [eb, set_owned]; rfl, by simp [comOf], eP⟩
  case echo nm by' to' x more =>
    obtain ⟨rfl, rfl⟩ := st.formal
    obtain ⟨z, ts, rfl, wt⟩ : ∃ z ts, q = z :: ts ∧ List.Forall₂ Fills _ ts := by cases w with | cons a b => exact ⟨_, _, rfl, b⟩
    obtain ⟨t1, t2, t3⟩ := tags_fill wt
    rw [List.flatten_cons, List.length_append] at ly sm
    step as ⟨bare, eba⟩
    have eba : bare.val = z.length := by scalar_tac
    step as ⟨r0, er0⟩
    step as ⟨tg', etg, _⟩
    step with hand_tags_spec h (v.2.2.2.2.1 ▸ takers_echo h (by rw [Out.route_eq]; simp [routeOf, v.1])) Out.signers_pre hp r0 tg' 0#usize (by simp) (row := fun _ => []) (by rw [er0]; simp [Std.Array.empty]) (by simp) (ts := ts)
      (by rw [etg, bytes_drop, hy, eba]; simp) t1 t2 e s as ⟨P', eP⟩
    step as ⟨hd, ehd, _⟩
    step with Plan.extend8 cm hd (by scalar_tac) as ⟨cm', ec⟩
    exact ⟨_, _, _, rfl, by rw [eb, set_owned]; rfl, by rw [ec, bytes_append, ehd, List.slice, List.drop_zero, bytes_take, hy, eba]; simp [comOf], eP⟩
  case batched nm x =>
    obtain ⟨z, ts, rfl, wz, wt⟩ : ∃ z ts, q = z :: ts ∧ Fills ([x], 0) z ∧ List.Forall₂ Fills _ ts := by
      cases w with | cons a b => exact ⟨_, _, rfl, a, b⟩
    obtain ⟨t1, t2, t3⟩ := tags_fill wt
    obtain ⟨s1, s2⟩ := spread_small st
    rw [List.flatten_cons, List.length_append] at ly sm
    step as ⟨bare, eba⟩
    have eba : bare.val = z.length := by scalar_tac
    step as ⟨hd, ehd, _⟩
    have ez : bytes hd.val = z := by rw [ehd, List.slice, List.drop_zero, bytes_take, hy, eba]; simp
    step with Out.spread h st hd (ez.trans (repack wz)) as ⟨rows, er⟩
    step with Out.symbols h st as ⟨sy, esy⟩
    step with len_one h.wide esy ((per_le _ _).trans_lt s1) as ⟨each, ee⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨tg', etg, _⟩
    step with hand_tags_spec h (by have := takers (fl := fl) h v.2.2.2.2.2.2; rwa [show partiesOn t fl.to = t.partyList from v.2.2.2.2.1] at this) List.prefix_rfl hp (alloc.vec.Vec.deref rows) tg' each (by omega)
      (row := fun j => MoulinMajority.pack [(x.1, t.groups x.2)] (codeword t.f (MoulinMajority.unpack [x] z) (G.point j)))
      (by rw [Plan.deref_val, er, ez, List.flatMap_def]) (fun _ => by rw [plen, ee]) (ts := ts)
      (by rw [etg, bytes_drop, hy, eba]; simp) t1 t2 e s as ⟨P', eP⟩
    step with Plan.truncate_spec as ⟨y', ey'⟩
    have : p.val < (back (alloc.vec.Vec.new U8)).length := by simp [eb, lt]
    step as ⟨_, back', _, eb'⟩
    refine ⟨_, _, _, rfl, ?_, by simp [comOf], eP⟩
    rw [eb', set_owned, eb, set_owned, List.set_set, ey', bytes_take, hy, eba]; simp [heldOf]
theorem hand_out_spec (h : QuorumFits c t) (st : Stands t n kept fl f) (hf : Handed f) {pc : Party G → List Bytes}
    (w : ∀ j ∈ t.partyList, List.Forall₂ Fills (sentForm (bareLink t n j) j f) (pc j))
    (E : alloc.vec.Vec (alloc.vec.Vec U8)) (hE : owned E.val = t.partyList.map fun j => (pc j).flatten) (cm : alloc.vec.Vec U8)
    (hc : cm.val.length < 2 ^ 49) (e : owned P.val = t.partyList.map pv) (s : ∀ j, (pv j).length < 2 ^ 49) :
    hand_out fl c E cm P ⦃ E' cm' P' => owned E'.val = t.partyList.map (fun j => heldOf f (pc j)) ∧
      bytes cm'.val = bytes cm.val ++ (f.senders t).flatMap (fun j => comOf f (pc j)) ∧
      owned P'.val = t.partyList.map fun j => pv j ++ (f.sources t j).flatMap fun i => ownOf t f i j (pc i) ⦄ := by
  have le := olds_le h
  have sm (j) (m : j ∈ t.partyList) : (pc j).flatten.length ≤ 2 ^ 34 := fills_flat (w j m) ▸ form_small h st m (by rintro m rfl; exact hf)
  obtain ⟨⟨a, z⟩, er, sp⟩ := spans_senders h st
  unfold hand_out hand_out_loop
  rw [er, bind_tc_ok]
  refine span_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8 × Slice (alloc.vec.Vec U8)) =>
    let D := (t.partyList.take k).drop a.val
    owned r.1.val = t.partyList.map (fun j => if j ∈ D then heldOf f (pc j) else (pc j).flatten) ∧
    bytes r.2.1.val = bytes cm.val ++ D.flatMap (fun j => comOf f (pc j)) ∧
    owned r.2.2.val = t.partyList.map fun j => pv j ++ (D.filter (j ∈ f.targets t ·)).flatMap fun i => ownOf t f i j (pc i))
    _ _ _ _ sp.1 (by simp [hE, e]) (fun k it it' ⟨E', cm', P'⟩ ak hk en ⟨i1, i2, i3⟩ => ?_) fun it ⟨E', cm', P'⟩ en ⟨i1, i2, i3⟩ => ?_
  · dsimp only at i1 i2 i3 ⊢
    have lt : k.val < t.partyList.length := by have := sp.2.1; dsimp only at this; omega
    have hk' := at_of lt
    generalize t.partyList[k.val] = i at hk'
    generalize hD : (t.partyList.take k.val).drop a.val = D at i1 i2 i3
    have sub : D ⊆ t.partyList := hD ▸ ((List.drop_sublist _ _).trans (List.take_sublist _ _)).subset
    have dl : D.length ≤ 128 := by rw [← hD]; simp; omega
    have nx : (t.partyList.take (k.val + 1)).drop a.val = D ++ [i] := by
      rw [List.take_add_one, hk', List.drop_append_of_le_length (by simp; omega), hD]; rfl
    have ni : i ∉ D := fun m => by
      obtain ⟨x, hx, u⟩ := List.getElem_of_mem (List.mem_of_mem_drop (hD ▸ m))
      simp only [List.length_take, List.getElem_take] at hx u
      have := (getElem_eq hk' (by omega)).1 u; omega
    have cl : cm'.val.length < 2 ^ 50 := by
      have := flatMap_le (L := D) (g := fun j => comOf f (pc j)) (B := 2 ^ 34) fun j m => by
        have := headD_le (pc j); have := sm j (sub m); unfold comOf; split <;> first | omega | exact Nat.zero_le _
      have u := congrArg List.length i2
      rw [bytes_length, List.length_append, bytes_length] at u
      have : D.length * 2 ^ 34 ≤ 128 * 2 ^ 34 := Nat.mul_le_mul_right _ dl
      omega
    refine spec_mono (hand_one h st hf hk' ((Spans.mem sp hk').2 ⟨ak, hk⟩) (w i (at_mem hk')) en E' (by rw [i1, List.getElem?_map, hk']; simp [ni])
      cm' cl i3 fun j => ?_) ?_
    · have := flatMap_le (L := D.filter (j ∈ f.targets t ·)) (g := fun i => ownOf t f i j (pc i)) (B := 2 ^ 35)
        fun i m => own_le st (sm i (sub (List.mem_filter.1 m).1))
      have : (D.filter (j ∈ f.targets t ·)).length * 2 ^ 35 ≤ 128 * 2 ^ 35 := Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans dl)
      have := s j
      rw [List.length_append]; omega
    · rintro _ ⟨E₂, cm₂, P₂, rfl, e1, e2, e3⟩
      refine ⟨rfl, ?_, by rw [nx, e2, i2, List.flatMap_append, List.append_assoc]; simp, ?_⟩
      · rw [e1, i1, nx]
        refine List.ext_getElem (by simp) fun x h1 h2 => ?_
        have hx : x < t.partyList.length := by simpa using h2
        simp only [List.getElem_set, List.getElem_map, List.mem_append, List.mem_singleton, getElem_eq hk' hx]
        by_cases u : k.val = x
        · simp [u, (getElem_eq hk' hx).2 u]
        · simp [u]
      · rw [e3, nx]
        refine List.map_congr_left fun j _ => ?_
        rw [List.filter_append, List.flatMap_append, List.append_assoc]
        by_cases u : j ∈ f.targets t i <;> simp [u]
  · simp only [hand_out_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    have e0 : (t.partyList.take z.val).drop a.val = f.senders t := sp.2.2.symm
    rw [e0] at i1 i2 i3
    have src (j) : f.sources t j = (f.senders t).filter (j ∈ f.targets t ·) := if_neg (by cases f <;> first | exact hf.elim | nofun)
    simp only [src]
    refine (spec_ok _).2 ⟨i1.trans (List.map_congr_left fun j m => ?_), i2, i3⟩
    split_ifs with u
    · rfl
    · have := w j m
      rw [form_off u, List.forall₂_nil_left_iff] at this
      rw [this]; unfold heldOf; split <;> rfl
end Refine.MoulinMajorityFull.Coordinator.Cf
