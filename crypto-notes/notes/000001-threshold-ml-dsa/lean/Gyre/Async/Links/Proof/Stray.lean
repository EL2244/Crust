import Gyre.Async.Links.Statement.Digests
import Gyre.Async.Proof.Approval
import Gyre.Async.Proof.Keys.True
import Gyre.Async.Quantum.Proof.Hashed.Keyed
/-! # With no luck, held outputs carry keys of the run -/
open Gyre.Async.Approval Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L] {p q : Game.Setup L} {u : Public} {H : Bytes → Common.Out} {c c' : Ctx Fq (V L) ℕ} {σ σ' : State ℕ (V L)}

theorem key_of_opened (hc : c.circ = p.circuit u H) {s : Sd L} {f : ℕ} {rho : List (V L)} {ys} (h : s.key = some (c.circ.key rho (Async.padded f (c.teeOn rho ys)))) :
    p.keyAt u s = u.key (p.omegaOf rho) fun i => (p.scalars (c.teeOn rho ys)).getD i 0 := by
  have e (xs ts) : c.circ.key xs ts = (vec fun i => ((u.2.1 (p.omegaOf xs) i).val : Fq),
      vec fun i : Fin 1536 => (p.scalars ts).getD i 0) := by rw [hc]; rfl
  have n1 {n : ℕ} (v : Fin n → Fq) (i : Fin n) (hn : n ≤ 3584) : p.sc (nth (vec v : V L) i) = v i := by
    rw [nth, dif_pos (by omega), Coupling.sc_vec, nth, dif_pos i.2]
  have len : (c.teeOn rho ys).length = 6 * 256 := by
    rw [Ctx.teeOn, hc, List.length_map]
    simp only [Setup.circuit, Plan.circ, Setup.whole]
    exact List.length_ofFn
  rw [e] at h
  generalize p.omegaOf rho = ω at h ⊢
  have r : (fun i => Fin.ofNat 256 (p.sc (nth (vec fun i => ((u.2.1 ω i).val : Fq) : V L) i.val)).val : Game.Rho) = u.2.1 ω :=
    funext fun i => by
      rw [n1 _ i (by norm_num), ZMod.val_cast_of_lt (lt_trans (u.2.1 ω i).2 (by norm_num [Common.q]))]
      exact Fin.ext (Nat.mod_eq_of_lt (u.2.1 ω i).2)
  simp only [Setup.keyAt, h, Option.getD_some, r]
  refine congrArg (Key.mk _ _) (funext fun i => (n1 (n := 1536) _ i (by norm_num)).trans ?_)
  obtain ⟨l, e⟩ : p.scalars (c.teeOn rho ys) <+: p.scalars (Async.padded f (c.teeOn rho ys)) := (Join.padded_prefix f _).map _
  rw [← e, List.getD_append _ _ _ _ (by rw [Base.Setup.scalars, List.length_map, len]; exact i.2)]
omit [Algebra Fq L] in
theorem used_along (g : Sd L) : used (along g σ) = (used σ).filter fun z => z.1.origin = g := by
  simp only [used, along, List.flatMap_map, List.filter_flatMap, List.filterMap_filter, List.filter_filterMap]
  congr 1; funext x; congr 1; funext y
  cases y <;> first | rfl | (simp only [descends, Option.filter_some]; done) | simp [descends]
theorem mem_along {g : Sd L} {k} : k ∈ (p.keysIn u c (along g σ)).map (·.1) ↔ ∃ s pub, (s, .pub, pub) ∈ used σ ∧ s.origin = g ∧
    k = u.key (p.omegaOf (valsAt pub.vals .rho)) fun i => (p.scalars (c.stepVals .none s pub .pub (c.truePt s 0))).getD i 0 := by
  simp only [Setup.keysIn, used_along, List.mem_map, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨y, ⟨⟨s, st, pub⟩, ⟨hu, ho⟩, e⟩, rfl⟩
    cases st <;> cases e
    exact ⟨s, pub, hu, ho, rfl⟩
  · rintro ⟨s, pub, hu, ho, rfl⟩
    exact ⟨_, ⟨(s, .pub, pub), ⟨hu, ho⟩, rfl⟩, rfl⟩
theorem held_along (g : Sd L) : Hashed.held c (along g σ) = Hashed.held c σ := by
  have same {β : Type} (φ : Fact ℕ (V L) → Option β) (h : ∀ s st run pub, φ (.used s st run pub) = none) (l : List (Fact ℕ (V L))) :
      (l.filter (descends g)).findSome? φ = l.findSome? φ := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.filter_cons]
      split
      · simp only [List.findSome?_cons, ih]
      · cases y <;> first | contradiction | simp only [List.findSome?_cons, h, ih]
  funext s i Hd
  have pts (x : Proc ℕ (V L)) : Proc.ptsOn { x with mem := x.mem.filter (descends g) } s i Hd = x.ptsOn s i Hd := same _ (fun _ _ _ _ => rfl) _
  exact Hashed.Keyed.held_map (fun x => { x with mem := x.mem.filter (descends g) }) rfl rfl (fun _ => same _ (fun _ _ _ _ => rfl) _) pts
    fun x => by funext v; simp only [Ctx.myPt, pts]
theorem mem_alongH {g : Sd L} {k} : k ∈ (Hashed.keysIn p u c (along g σ)).map (·.1) ↔ ∃ s pub, (s, .pub, pub) ∈ used σ ∧ s.origin = g ∧
    k = u.key (p.omegaOf (valsAt pub.vals .rho)) fun i => (p.scalars (c.stepVals .none s pub .pub (Hashed.held c σ s))).getD i 0 := by
  simp only [Hashed.keysIn, used_along, held_along, List.mem_map, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨y, ⟨⟨s, st, pub⟩, ⟨hu, ho⟩, e⟩, rfl⟩
    cases st <;> cases e
    exact ⟨s, pub, hu, ho, rfl⟩
  · rintro ⟨s, pub, hu, ho, rfl⟩
    exact ⟨_, ⟨(s, .pub, pub), ⟨hu, ho⟩, rfl⟩, rfl⟩
theorem stray_congr {K K'} (holds : ∀ o, σ'.Had (.holds o) ↔ σ.Had (.holds o))
    (keys : ∀ g k, k ∈ (K' (along g σ')).map (·.1) ↔ k ∈ (K (along g σ)).map (·.1)) : Stray p u σ' K' ↔ Stray p u σ K := by
  simp only [Stray, holds, List.eq_nil_iff_forall_not_mem, keys]
theorem pub_used (Hy : Output.Hyps c σ) (hR : c.Reachable .none σ) (hU : c.UsedPrescribed .none σ) : ∀ (n : ℕ) (o : Async.Out ℕ (V L)),
    o.sid.src.length = n → σ.Had (.holds o) → o.body.key.isSome → ∃ s pub, σ.Had (.used s .pub 1 pub) ∧ s.origin = o.sid.origin := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro o hn ho hk
  obtain ⟨hJ, -, -, -, x, hx, -, -, -, acks, cs, rho, pb, -, -, hb, e⟩ := Hy.shown o ho
  by_cases hf : o.sid.fromBlank = true
  · exact ⟨_, (Coupling.Chain.used_of_opened hR hU (st := .pub) rfl ⟨x, hx, (hb hf).2⟩).imp fun _ h => ⟨h, rfl⟩⟩
  rw [e, Output.mkOut_key, if_neg hf, Sid.key] at hk
  cases hsrc : o.sid.src with
  | nil => rw [Output.out_nil hsrc] at hk; cases hk
  | cons y rest =>
    have ho' := Output.out_cons hsrc
    rw [ho'] at hk
    rw [Output.origin_of_out ho']
    exact ih rest.length (by rw [← hn, hsrc]; simp) _ rfl ((Hy.joinedOk _ hJ).2.2.2.1 _ ho') hk
section
variable (hc : c.circ = p.circuit u H) (hG : c.Good) (hB : c.BitsOk) (hR : c.Reachable .none σ) (hL : c.NoLuck σ)
include hc hG hB hR hL
/-- With no luck, each held output with a key has the key that its own key generation gives. -/
theorem not_stray : ¬ Stray p u σ (p.keysIn u c) := by
  have Hy : Output.Hyps c σ := ⟨hG, Output.inv_reach _ hR, Top.heldShown _ hG σ hR, Top.joinedOk _ hG σ hR,
    Top.oneDecision _ hG σ hR, Top.oneFamily _ hG σ hR hL, Top.decodedTrue _ hG σ hR hL⟩
  have hU := Top.usedPrescribed _ hG σ hR hL
  rintro ⟨s, ⟨o, ho, hh⟩, hk, no⟩
  have eo := Output.origin_of_out (Option.mem_def.1 ho)
  have ek : s.key = o.body.key := by rw [Sid.key, Option.mem_def.1 ho]; rfl
  obtain ⟨-, -, ys, hys, hkey, -⟩ := Output.held_true Hy hB _ o rfl hh
  rw [← ek, ← eo] at hkey
  rw [← eo] at hys
  split_ifs at hkey
  · rw [hkey] at hk; cases hk
  rcases no with e | ⟨k, hk', ne⟩
  · obtain ⟨s', pub, hp, e'⟩ := pub_used Hy hR hU _ o rfl hh (ek ▸ hk)
    exact List.ne_nil_of_mem (mem_along.2 ⟨s', pub, Coupling.mem_used.2 ⟨1, hp⟩, e'.trans eo.symm, rfl⟩) e
  obtain ⟨s', pub, hu, e', rfl⟩ := mem_along.1 hk'
  obtain ⟨run, hp⟩ := Coupling.mem_used.1 hu
  have hP := (Coupling.Chain.run_one hU rfl hp).2
  have hb := Coupling.Chain.blank_of (.inr rfl) hP
  have hD := Output.presc_held hP
  have hJ := Output.held_joined Hy.inv hD
  have hb' := hb
  simp only [Sid.fromBlank, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at hb'
  obtain ⟨-, o', ho', hy⟩ := hb'
  rw [← e'] at hys hkey
  obtain ⟨hf, hw⟩ := Output.wires_of_blank Hy hJ ho' (Output.held_true Hy hB _ o' rfl ((Hy.joinedOk _ hJ).2.2.2.1 o' ho')) hy hys hD
  refine ne ?_
  rw [key_of_opened hc hkey]
  simp only [Ctx.stepVals, Ctx.reshareVals, show Faults.none Flag.rhoNotAlone = false from rfl, Bool.false_eq_true, if_false]
  rw [Output.presc_wires hP, (Coupling.Chain.rho_read hG hb hP).2, hw, hf]
/-- The same with t read from the points of honest members. -/
theorem not_strayH : ¬ Stray p u σ (Hashed.keysIn p u c) := by
  refine fun w => not_stray hc hG hB hR hL ((stray_congr (fun _ => .rfl) fun g k => ?_).1 w)
  rw [mem_along, mem_alongH]
  refine exists_congr fun s => exists_congr fun pub => and_congr_right fun hz => ?_
  obtain ⟨run, hu⟩ := Coupling.mem_used.1 hz
  have one : pub.deals.length = 1 := by
    rcases (Top.usedCounted c hG σ hR s _ run pub hu).2.2.2 with h | h
    · exact h.2
    · obtain ⟨_, e⟩ := Opening.pre_of_mul h.2.1
      cases e
  obtain ⟨D, hD⟩ := List.length_eq_one_iff.1 one
  obtain ⟨x, hx, hu⟩ := hu
  have he := (Top.heldCounts c hG σ hR s 1 D ⟨x, hx, (Top.afterHold c hG σ hR x hx s _ run pub hu).2.2.1 0 D (by rw [hD]; rfl)⟩).1
  have e : c.stepVals .none s pub .pub (c.truePt s 0) = c.stepVals .none s pub .pub (Hashed.held c σ s) := by
    refine Opening.stepVals_congr (fun b d hd v hv => ?_) _
    rw [hD] at hd hv
    cases b with
    | zero =>
      have h0 : d.2.prev = [] := List.length_eq_zero_iff.1 (Nat.succ.inj (Opening.counted_b hd))
      exact (Hashed.Keyed.held_true hG hR hL he hd (h0 ▸ hv)).symm
    | succ b => simp [Ctx.countedAll] at hd
  rw [e]
end
/-- Each held output was moved by the committee of its session. -/
theorem moved_of_held (hG : c.Good) (hR : c.Reachable .none σ) {o} (ho : σ.Had (.holds o)) : Moved c σ o := by
  obtain ⟨-, hro, -, -, x, hx, -, -, -, acks, -, -, -, hh, -⟩ := Top.heldShown _ hG σ hR o ho
  have hk := (Output.held_log (Output.inv_reach _ hR) ⟨x, hx, hh⟩).2.1
  have hL := Basic.loc_reach c σ hR
  obtain ⟨hex, s1, k1, hd1, hs, hnd, ht, hq⟩ := (hL x hx).1 _ hh
  cases hd1
  obtain ⟨s0, k0, hd0, ⟨j0, sh0, hj0⟩, -⟩ := (hL x hx).1 _ hex
  cases hd0
  have hco := (Basic.joined_committeeOk c hR hx hj0).1
  refine ⟨hro, acks, hs, ?_, ht, ?_, fun j hj hj2 => ?_⟩
  · simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hnd, fun h hh => (hq h hh).1⟩
  · have h1 := Basic.honest_count hco hnd fun h hh => (hq h hh).1
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hco
    have h2 := hco.1.1.2.2.1
    simp only [Sid.t, Sid.f] at h1 ht ⊢
    omega
  obtain ⟨w, hw, hpw, hew⟩ := Basic.echo_source c hR hx hex (hq j hj).2 hj2
  obtain ⟨s2, k2, hd2, ⟨j2, sh2, hj2⟩, -⟩ := (hL w hw).1 _ hew
  cases hd2
  obtain ⟨-, -, -, h4, -, h6⟩ := (hL w hw).1 _ hj2
  exact ⟨w, hw, hpw, hew, h4.resolve_left hk, fun o' ho' => (h6.2 o' ho').1⟩
theorem not_astray {K} (hG : c.Good) (hR : c.Reachable .none σ) (h : ¬ Stray p u σ K) : ¬ Astray p u c σ K :=
  fun w => w.elim h fun ⟨_, a, b⟩ => b (moved_of_held hG hR a)
/-- A held message has a held output with a key under it. -/
theorem keyed_held (hG : c.Good) (hR : c.Reachable .none σ) {s j m} (h : σ.Had (.held (.msg s j m))) :
    ∃ o, σ.Had (.holds o) ∧ o.body.key.isSome := by
  obtain ⟨x, hx, hm⟩ := h
  obtain ⟨hs, s', k, e, j', sh, hj⟩ := Basic.held_ok _ hR hx hm
  cases e
  have ok := Top.joinedOk _ hG σ hR s ⟨j', sh, x, hx, hj⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (ok.2.2.2.2 hs)
  obtain ⟨o, ho, hy⟩ := Option.bind_eq_some_iff.1 hy
  exact ⟨o, ok.2.2.2.1 o ho, by rw [hy]; rfl⟩

/-- A map on facts that keeps echoes of messages, approvals and held outputs, and makes no new one. -/
def Quiet (g : Fact ℕ (V L) → Fact ℕ (V L)) : Prop := ∀ y, (∀ s i n, g y = .echoed (.msg s i n) ↔ y = .echoed (.msg s i n)) ∧
  (∀ t, g y = .ok t ↔ y = .ok t) ∧ (∀ o, g y = .holds o ↔ y = .holds o) ∧ ∀ s a, g y = .echoed (.fix s a) ↔ y = .echoed (.fix s a)
theorem quiet_move (m : Rename.Mv Fq (V L) ℕ) (a) : Quiet (m.fact a) := fun y => by
  cases y <;> simp [Rename.Mv.fact]
  rename_i e; cases e <;> simp [Rename.onEntry]
theorem quiet_open (O : Hashed.Opn ℕ (V L)) (a) : Quiet (O.fact a) := fun y => by
  cases y <;> simp [Hashed.Opn.fact]
  rename_i e; cases e <;> simp [Hashed.Opn.entry]
section
variable {G : Proc ℕ (V L) → Proc ℕ (V L)} {g : ℕ → Fact ℕ (V L) → Fact ℕ (V L)} (hp : σ'.procs = σ.procs.map G)
  (hG : ∀ x, (G x).party = x.party ∧ (G x).mem = x.mem.map (g x.party)) (hg : ∀ a, Quiet (g a))
include hp hG hg
omit [Algebra Fq L] in
theorem holds_map (o) : σ'.Had (.holds o) ↔ σ.Had (.holds o) := by
  simp only [State.Had, hp, List.mem_map, exists_exists_and_eq_and, (hG _).2, (hg _ _).2.2.1, exists_eq_right]
theorem backed_map (hc : c'.cor = c.cor) {k msg} : Backed p u c' σ' k msg ↔ Backed p u c σ k msg := by
  have e : c'.honest = c.honest := by funext s j; simp only [Ctx.honest, hc]
  simp only [Backed, e, hp, List.mem_map, exists_exists_and_eq_and, (hG _).1, (hG _).2, (hg _ _).1, (hg _ _).2.1, exists_eq_right]
theorem astray_map (hc : c'.cor = c.cor) {K K'} (h : Stray p u σ' K' ↔ Stray p u σ K) : Astray p u c' σ' K' ↔ Astray p u c σ K := by
  have e : c'.honest = c.honest := by funext s j; simp only [Ctx.honest, hc]
  simp only [Astray, h, holds_map hp hG hg, Moved, e, hp, List.mem_map, exists_exists_and_eq_and, (hG _).1, (hG _).2, (hg _ _).2.1,
    (hg _ _).2.2.1, (hg _ _).2.2.2, exists_eq_right]
end
theorem astray_same (hc : c'.cor = c.cor) {K K'} (h : Stray p u σ K' ↔ Stray p u σ K) : Astray p u c' σ K' ↔ Astray p u c σ K :=
  astray_map (G := id) (g := fun _ => id) (List.map_id _).symm (fun _ => ⟨rfl, (List.map_id _).symm⟩) (fun _ _ => by simp) hc h
theorem along_move (m : Rename.Mv Fq (V L) ℕ) (g : Sd L) : along g (m.state σ) = m.state (along g σ) := by
  simp only [along, Rename.Mv.state, List.map_map]
  congr 2; funext x
  simp only [Function.comp_apply, Rename.Mv.proc, List.filter_map]
  congr 3; funext y; cases y <;> rfl
theorem along_open (O : Hashed.Opn ℕ (V L)) (g : Sd L) : along g (O.state σ) = O.state (along g σ) := by
  simp only [along, Hashed.Opn.state, List.map_map]
  congr 2; funext x
  simp only [Function.comp_apply, Hashed.Opn.proc, List.filter_map]
  congr 3; funext y; cases y <;> rfl
end Gyre.Async.Links
