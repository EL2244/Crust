import Refine.GyreHelpedBatch.Proof.Play.Slots
import Refine.GyreHelped.Proof.HandsOff
import Refine.GyreHelped.Proof.HandOff
/-! # A hand-off: the model's move, the values and the sender -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {T : Tab c}
theorem under_mapM {α β : Type} {f : α → Host c β} : ∀ {u : List α} {v : List β}, Under T (u.mapM f) v →
    List.Forall₂ (fun a b => Under T (f a) b) u v
  | [], v, h => by rw [List.mapM_nil] at h; exact under_pure.1 h ▸ .nil
  | a :: u, v, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := under_bind.1 h
    obtain ⟨w, h2, h⟩ := under_bind.1 h
    exact under_pure.1 h ▸ .cons h1 (under_mapM h2)
theorem under_each {β : Type} : ∀ {n : ℕ} {f : Fin n → Host c β} {v : Fin n → β}, Under T (each n f) v → ∀ i, Under T (f i) (v i)
  | 0, _, _, _ => fun i => i.elim0
  | n + 1, f, v, h => by
    obtain ⟨b, h1, h⟩ := under_bind.1 h
    obtain ⟨w, h2, h⟩ := under_bind.1 h
    obtain rfl := under_pure.1 h
    exact Fin.cases h1 (under_each h2)

/-! ## The public part -/
/-- The public part of a group, lane by lane. -/
def lanesOf' (o : Circuit.Out c.k Fq) : Fin c.k → Lane := fun s => (o.void s, fun i => .ofNat 1024 (o.d i s).val)
theorem shown_lanes {n : ℕ} (L : List (Circuit.Out c.k Fq)) (h : n = L.length) :
    shownBytes (fun p : Fin n => lanesOf' L[p]) = L.flatMap (fun z => (readyOf z).shown) ∧
    L.map (pubOf (p := c.p)) = ofFn fun (p : Fin n) l => ((lanesOf' L[p] l).1, (lanesOf' L[p] l).d) := by
  subst h
  have e {γ : Type} (f : Circuit.Out c.k Fq → γ) : ofFn (fun p : Fin L.length => f L[p]) = L.map f :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  refine ⟨?_, (e fun z => fun l => ((lanesOf' z l).1, (lanesOf' z l).d)).symm ▸ rfl⟩
  rw [shownBytes, e lanesOf', List.flatMap_map]
  refine List.flatMap_congr fun z _ => ?_
  simp only [Ready.shown, shownBytes, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl
/-- Groups below `t` as members of `Fin t`. -/
theorem groups_fin {t : ℕ} {G : List Fq} (h : ∀ g ∈ G, g.val < t) : ∃ I : List (Fin t), G = I.map (fun i => (i.val : Fq)) ∧
    ∀ i ∈ I, ((i.val : Fq)).val = i.val := by
  induction G with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons g G ih =>
    obtain ⟨I, e, f⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨⟨g.val, h g List.mem_cons_self⟩ :: I, by simp [← e], fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · simp
    · exact f i hi

/-! ## The values that a sender sends -/
/-- The model's message for one group is the crate's. -/
theorem sent_flat {P : Setting} (O' : Oracles) (sp : Sender P) {q : GyreHelped.Request} (hq : q.Rules P) (l : Dig) (g : Fq) (R : Ready P.k)
    (v : Share P.N) (rs : Fin P.N → Share P.N) (hv : v.flat (q.S P) = (R.outputs sp.key.K).flat (q.S P))
    (hr : ∀ j ∈ q.S P, ∀ i < P.width, ((rs j).flat (q.S P)).getD i 0 = GyreHelped.masks O' (sp.key.holder j) sp.key.me j l g i) :
    Share.flat (q.S P) (Deal.handoffSent (q.S P).toFinset v rs) = sp.sent O' q l g R := by
  obtain ⟨-, -, f3, -, f5, -⟩ := hq.facts
  refine List.ext_getElem (by rw [Share.flat_length, Hand.sent_length, f3]; rfl) fun i h1 h2 => ?_
  rw [Hand.sent_length] at h2
  rw [Hand.getElem_getD, ← Hand.flatAt_apply, Deal.handoffSent, map_sub, map_sum, Hand.sum_toFinset_at f5, Hand.flatAt_apply, hv]
  simp only [Sender.sent, List.getElem_map, List.getElem_range, Handoff.message, Hand.flatAt_apply]
  exact congrArg _ (sum_congr rfl fun j _ => hr _ (List.getElem_mem _) i h2)
theorem flat_tags {N : ℕ} (S : List (Fin N)) {a b c d} {y y' : Fin N → F11} (h : ∀ i ∈ S, y i = y' i) :
    Share.flat S (a, b, c, d, y) = Share.flat S (a, b, c, d, y') := by
  unfold Share.flat flatF
  rw [List.flatMap_congr (g := fun i => ofFn (coords (y' i))) fun i hi => by rw [show (a, b, c, d, y).2.2.2.2 i = y' i from h i hi]]

/-! ## The sender -/
variable {O key} {ω : Table c.p lock} {n : ℕ} {e : Entry c} {m : Proc c.p c.k} {o : KeyOut c.p lock slots} {y : Node}
/-- The specification's sender of a batch that passed with `outs`. -/
def senderOf (key : Keys c) (e : Entry c) (o : KeyOut c.p lock slots) (outs : Fin e.t → Circuit.Out c.k Fq) :
    Sender (c.setting e.r (o.rho, o.t)) :=
  ⟨helperOf key e.j e.r o, e.y.rid, ofFn fun g => (readyOf (outs g), decide (g.val ∈ e.spent)), ofFn (dig e.r)⟩
theorem map_ok {α β : Type} (f : α → β) (a : α) : f <$> (ok a : Result α) = ok (f a) := by
  show (ok a : Result α) >>= (fun x => ok (f x)) = _
  simp
theorem readies {κ : ℕ} {kid : Bytes} : ∀ {u : List circuit.Attempts} {v : List (Circuit.Out κ Fq)}, List.Forall₂ (GivesOut kid) u v →
    ∃ l, u.mapM (fun a => Prod.fst <$> a.ready) = ok l ∧ List.Forall₂ (fun r z => IsReady r (readyOf z) ∧ bytes r.kid.val = kid) l v
  | _, _, .nil => ⟨[], rfl, .nil⟩
  | _, _, .cons h t => by
    obtain ⟨⟨r, a'⟩, e, h1, h2, -⟩ := WP.spec_imp_exists h
    obtain ⟨l, e', h'⟩ := readies t
    exact ⟨r :: l, by rw [List.mapM_cons, e, e']; simp [map_ok, pure], .cons ⟨h1, h2⟩ h'⟩
theorem sends_ok [Wide] (O' : Oracles) (h : NodeOk O key ω n e m o y) (hs : e.y.stage = .passed) {outs}
    (hm : HEq (m.signAt GyreHelped.expand ω m.view) (Plan.pass outs : Plan c.k Fq (Fin e.t → Circuit.Out c.k Fq)))
    (hn : e.y.node (base O key ω n e) (e.part key (GyreHelped.expand o.rho)) = .pass outs) :
    ∃ z, @Node.sends (calls O') y = ok (some z) ∧ IsSender z (senderOf key e o outs) := by
  cases hz : y.sender with
  | some z =>
    obtain ⟨-, outs', e1, e2⟩ := h.sender z hz
    obtain rfl : outs' = outs := Plan.pass.inj (eq_of_heq (e1.symm.trans hm))
    exact ⟨z, by unfold Node.sends; rw [hz], e2⟩
  | none =>
    letI := calls O
    have st := h.inv.ends.1.2 hs
    obtain ⟨⟨k1, k2⟩, f⟩ := h.inv.facts
    rw [st] at f
    obtain ⟨-, nm, a, ya, na⟩ := f
    obtain rfl : a = outs := Plan.pass.inj (na.symm.trans hn)
    obtain ⟨l, el, hl⟩ := readies ya
    have len : l.length = e.t.val := by simpa using hl.length_eq
    have big : l.length ≤ Usize.max := by have := e.t.2; have := c.caps.2; have := usize_big; dsimp only [Scene.p] at *; omega
    have rd : List.Forall₂ IsReady l (ofFn fun g => readyOf (a g)) := by
      rw [show (ofFn fun g => readyOf (a g)) = (ofFn a).map readyOf by rw [List.map_ofFn]; rfl, List.forall₂_map_right_iff]
      exact hl.imp fun _ _ h => h.1
    obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((@sends _ (calls O').toExt O' _ _ (plays_ext O') h.pub).1 y.sk _ y.helper.kid y.helper.rid
      y.helper.shape (.from l big) h.sk)
    have pre : ((bytes y.helper.kid.val = (c.setting e.r (o.rho, o.t)).kid ∧ nats y.helper.shape.val = [c.M, c.h, c.k]) ∧
        ∀ g ∈ l, g.kid = y.helper.kid) := ⟨⟨k1, k2⟩, fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      exact Aeneas.Std.Array.ext _ _ (bytes_injective (((List.forall₂_iff_get.1 hl).2 i hi (hl.length_eq ▸ hi)).2.trans k1.symm))⟩
    rw [show l = (alloc.vec.Vec.from l big).val from (alloc.vec.Vec.from_val _ _).symm] at pre rd
    cases r with
    | none => exact absurd ⟨pre, _, rd⟩ hr
    | some z =>
      obtain ⟨-, G, hG, eg, hz'⟩ := hr
      refine ⟨z, ?_, hz'.key, hz'.rid.trans nm.rid, ?_, ?_, hz'.kid⟩
      · obtain ⟨back, e1⟩ : ∃ back, y.helper.program_mut (@program (calls O')) = ok (some y.helper.program, back) := by
          unfold engine.Helper.program_mut
          rw [step_passed, bind_tc_ok, if_pos (by simp [st])]
          exact ⟨_, rfl⟩
        unfold Node.sends
        rw [hz]
        dsimp only
        rw [e1]
        rw [bind_tc_ok]
        show (List.mapM _ y.helper.program.parts.val >>= vecOf) >>= _ = _
        rw [el, bind_tc_ok, vecOf, dif_pos big, bind_tc_ok]
        simp only [engine.Helper.impl.kid, engine.Helper.impl.rid, engine.Helper.impl.shape, bind_tc_ok, er, need]
      · rw [eg]
        have : List.Forall₂ (fun v (g : Ready c.k × Bool) => IsReady v g.1) (alloc.vec.Vec.from l big).val
            (ofFn fun g => (readyOf (a g), decide (g.val ∈ e.spent))) := by
          refine List.forall₂_iff_get.2 ⟨by simpa using len, fun i h1 h2 => ?_⟩
          simpa using (List.forall₂_iff_get.1 rd).2 i h1 (rd.length_eq ▸ h1)
        exact this
      · have : G.length = e.t.val := by rw [← hG.length_eq, alloc.vec.Vec.from_val]; exact len
        rw [hz'.spent]
        show _ = (ofFn fun g : Fin e.t => (readyOf (a g), decide (g.val ∈ e.spent))).map (·.2)
        rw [h.fresh hz]
        exact List.ext_getElem (by simp [this]) fun i _ _ => by simp
end Refine.GyreHelpedBatch.Play
