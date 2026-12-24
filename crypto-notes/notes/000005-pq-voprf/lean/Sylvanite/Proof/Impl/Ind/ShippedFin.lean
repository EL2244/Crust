import Sylvanite.Proof.Impl.Ind.ShippedRel
/-! Finalize. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Hold Tok Tok.Engine Impl.Tok Impl.Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
open scoped Classical
variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {g : Config} {sh : sylvanite_core.scheme.Shape}
  {shows : Bool}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q} {M : Model Q R}
  {short : Bytes → Comp Q R (Option Bytes)}


variable {ρ : Serves I g sh S short H} {c c' : S.Clients} {p : Client K St} {d : Ideal g} {out : ℕ → List Bytes}
  {v num : ℕ} {h h₁ h' : holder.Holder K St} {k k₁ : Link} {x x₁ : Seat} {e : Host} {n : U64} {resp : V} {now : U64}

namespace Ending
abbrev aged (d : Ideal g) (k : Link) (e : Host) : Link :=
  if e.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k

theorem act_stay (ok) : d.act v k e false ok (.Finalize n resp now) =
    { d with link := update d.link v (some (some (aged d k e))) } := by
  simp only [Ideal.act]
  split
  · rename_i h; simp at h
  · rw [update_eq_self]

theorem act_go {r t} (ok) (z : d.job n.val = .sent v r t) (rd : e.read = true) (a : d.count.val < g.limit.val)
    (a' : (aged d k e).due < g.burst.val) :
    let d' := d.act v k e true ok (.Finalize n resp now)
    let up := (e.first.wrote && !(e.first.saved && ok && e.second.wrote)).toNat
    d'.inputs = d.inputs ∧ d'.period = d.period ∧ d'.count.val = d.count.val + up ∧
    d'.link = update d.link v (some (some { aged d k e with due := (aged d k e).due + up })) ∧
    d'.job = update d.job n.val (if !e.first.saved then .sent v r t else if ok then .got r t () else .over) := by
  simp only [Ideal.act]
  split
  · rename_i q _; cases z.symm.trans q
    rw [if_neg (not_not.2 rfl)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rename_i q; exact (q v r t z (by simp only [aged] at a'; simp only [rd, a, decide_true, Bool.true_and] at a' ⊢; simpa using a')).elim

theorem grows (ph : x₁.phase = x.phase) {x'} (G : Grows c c' x₁ x') : Grows c c' x x' :=
  ⟨G.keys, G.valid, G.len, by simpa only [Sent, ph] using G.sessions, by simpa only [Sent, ph] using G.sent⟩

/-- No job ends. -/
theorem kept (a : Here p d out) (t : Paired ρ c p.job d.period v h₁ k₁ num x₁) {d' : Ideal g} {rc : V} {up s : ℕ}
    (i : d'.inputs = d.inputs) (pe : d'.period = d.period) (j : d'.job = d.job)
    {k'} (l : d'.link = update d.link v (some (some k')))
    (r : ∃ per cnt, Holds rc.val per cnt ∧ cnt ≤ g.limit.val ∧ per ≤ d.period * g.period.val ∧
      d'.count.val = if per < d.period * g.period.val then 0 else cnt)
    (ek : k' = { k₁ with due := k₁.due + up }) (le : up ≤ s) (w : WF h') (eh : h' = { h₁ with spent := h'.spent })
    (sp : h'.spent.val = h₁.spent.val + s) (er : s = 0 ∨ h₁.era.val = k₁.era * g.period.val) (b : Bool) (hb : b = x₁.loaded) :
    Here { p with obj := update p.obj v (some (some h')), record := rc } d' (update out n.val (out n.val)) ∧
    Paired ρ c p.job d.period v h' k' (if b then num else c.keys.length) { x₁ with spent := x₁.spent + s } := by
  subst ek hb
  have o := t.obj.renum c.keys.length
  refine ⟨⟨i ▸ a.inputs, j ▸ a.job, pe ▸ a.period, pe ▸ r, fun u => ?_, fun b u r t q => ?_, by rw [update_eq_self]; exact a.out⟩,
    ⟨?_, t.jobs, ?_, ?_⟩⟩
  · simp only [l, update_apply]; split
    exacts [rfl, a.names u]
  · simp only [update_apply]; split
    exacts [⟨_, rfl⟩, a.home _ _ _ _ q]
  · have := o.spent
    rw [eh] at w ⊢
    exact { o with wf := w, spent := by dsimp only; omega }
  · have := t.era
    have : h'.era = h₁.era := by rw [eh]
    dsimp only; rw [this]; omega
  · have := t.due; dsimp only; omega

/-- Job `n` ends. -/
theorem ended (a : Here p d out) (t : Paired ρ c p.job d.period v h₁ k₁ num x₁) {d' : Ideal g} {rc : V} {up s j r tg}
    (z : x₁.phase n.val = .sent j r tg) (one : ∀ a a' j, Sent x₁ a j → Sent x₁ a' j → a = a')
    {st : Stage (List Bytes)} (ns : ∀ w r t, st ≠ .sent w r t) {y} (ho : ∀ r t y', st = .got r t y' → y = y')
    (i : d'.inputs = d.inputs) (pe : d'.period = d.period) (jb : d'.job = update d.job n.val st.forget)
    {k'} (l : d'.link = update d.link v (some (some k')))
    (hr : Holds rc.val (d.period * g.period.val) d'.count.val)
    (ek : k' = { k₁ with due := k₁.due + up }) (le : up ≤ s) (w : WF h') {h₂} (pt : Puts h₁ n none h₂)
    (eh : h' = { h₂ with spent := h'.spent }) (sp : h'.spent.val = h₁.spent.val + s)
    (er : h₁.era.val = k₁.era * g.period.val) (b : Bool) (hb : b = x₁.loaded)
    (hk : c'.keys = c.keys) (hv : c'.valid = c.valid) (ln : c'.sessions.length = c.sessions.length)
    (hs : ∀ j' y, j' ≠ j → c.sessions[j']? = some y → c'.sessions[j']? = some y) {x' : Seat}
    (ex : x' = { x₁ with phase := update x₁.phase n.val .over, spent := x₁.spent + s }) :
    Here { p with obj := update p.obj v (some (some h')), record := rc, job := update p.job n.val st } d' (update out n.val y) ∧
    Paired ρ c' (update p.job n.val st) d.period v h' k' (if b then num else c.keys.length) x' ∧
    (∀ a v' r t, v' ≠ v → (update p.job n.val st a = .sent v' r t ↔ p.job a = .sent v' r t)) ∧ Grows c c' x₁ x' := by
  subst ek hb ex
  have o := t.obj.renum c.keys.length
  have zj : p.job n.val = .sent v r tg := (t.jobs _ _ _).2 ⟨_, z⟩
  have back : ∀ {a w r t}, update p.job n.val st a = .sent w r t → a ≠ n.val ∧ p.job a = .sent w r t := fun {a w r t} q => by
    by_cases f : a = n.val
    · rw [f, update_self] at q; exact (ns _ _ _ q).elim
    · exact ⟨f, by rwa [update_of_ne f] at q⟩
  have back' : ∀ {a j r t}, update x₁.phase n.val .over a = .sent j r t → a ≠ n.val ∧ x₁.phase a = .sent j r t := fun {a w r t} q => by
    by_cases f : a = n.val
    · rw [f, update_self] at q; cases q
    · exact ⟨f, by rwa [update_of_ne f] at q⟩
  obtain ⟨e₁, jo, op⟩ := pt
  have ne : ∀ d' : U64, d'.val = n.val ↔ d' = n := fun d' => ⟨UScalar.eq_of_val_eq, fun e => e ▸ rfl⟩
  have jo' : ∀ d', job h' d' = if d' = n then none else job h₁ d' := fun d' => by rw [eh]; exact jo d'
  have ky : h'.key = h₁.key := by rw [eh, e₁]
  obtain ⟨fi, sn⟩ := sent_set o.fin n.val .over
  refine ⟨⟨i ▸ a.inputs, fun u => ?_, pe ▸ a.period, ⟨_, _, hr, Nat.le_of_lt_succ d'.count.2, pe ▸ le_rfl, by simp [pe]⟩,
      fun u => ?_, fun b u r t q => ?_, fun u r t y' q => ?_⟩,
    ⟨⟨w, by rw [eh, e₁]; exact o.same, by rw [eh, e₁]; exact o.calm, by rw [eh, e₁]; exact o.named, hv ▸ o.gate,
      ky ▸ o.loaded, by rw [ky, hk]; exact hk ▸ o.key, fun u j' r t q => ?_, fun u q => ?_, fi, ?_, ?_⟩,
      fun u r t' => ?_, ?_, ?_⟩, fun u w r t f => ⟨fun q => (back q).2, fun q => ?_⟩,
    ⟨hk ▸ fun _ _ e => e, hv ▸ fun _ e => e, ln.ge, fun j' y f => hs j' y fun q => f _ ⟨_, _, q ▸ z⟩, 0,
      fun u j' ⟨_, _, q⟩ => .inl ⟨_, _, (back' q).2⟩⟩⟩
  · simp only [jb, update_apply]; split
    exacts [rfl, a.job u]
  · simp only [l, update_apply]; split
    exacts [rfl, a.names u]
  · simp only [update_apply]; split
    exacts [⟨_, rfl⟩, a.home _ _ _ _ (back q).2]
  · simp only [update_apply] at q ⊢; split at q
    · rw [if_pos ‹_›]; exact ho _ _ _ q
    · rw [if_neg ‹_›]; exact a.out _ _ _ _ q
  · obtain ⟨f, q⟩ := back' q
    obtain ⟨y, κ, b, σ, f₁, f₂, f₃, f₄⟩ := o.sent u j' r t q
    exact ⟨y, κ, b, σ, by rw [jo', if_neg (mt (ne _).2 f)]; exact f₁, ky ▸ f₂,
      hs _ _ (fun q' => f (one _ _ _ ⟨_, _, q' ▸ q⟩ ⟨_, _, z⟩)) f₃, f₄⟩
  · rw [jo']; split
    · rfl
    · exact o.idle u (by dsimp only at q; rwa [update_of_ne (mt (ne _).1 ‹_›)] at q)
  · obtain ⟨_, _, _, _, ej, -⟩ := o.sent n _ _ _ z
    have := o.opened
    have o' : Hold.opened h' = Hold.opened h₂ := by rw [eh]; rfl
    rw [z] at sn
    simp only [ej, Option.toList_some, Option.toList_none, List.length_cons, List.length_nil, Phase.isSent,
      Bool.toNat_true, Bool.toNat_false] at op sn
    dsimp only; omega
  · have := o.spent; dsimp only; omega
  · dsimp only
    by_cases f : u = n.val
    · subst f; simp only [update_self]; exact ⟨fun q => (ns _ _ _ q).elim, nofun⟩
    · simp only [update_of_ne f]; exact t.jobs u r t'
  · have := t.era
    have : h'.era = h₁.era := by rw [eh, e₁]
    dsimp only; rw [this]; omega
  · have := t.due; dsimp only; omega
  · rw [update_of_ne, q]; rintro rfl; cases zj.symm.trans q; exact f rfl
end Ending
open Ending

set_option linter.unusedSimpArgs false in
theorem steps_finalize (O : Ops I Bridge.once) (hM : M.Fixed H) (n resp now e) : Matches ρ M (.Finalize n resp now) e := by
  intro c p d out v h k num x u a q l t _ one
  have o := t.obj
  have bg := fun G => begin_ok (rc := p.record) (y := .Finalize n resp p.clock) (e := e) (G := G) O o.wf o.calm trivial
  have stay : ∀ why, why ≠ .Verify → ∀ {h₁ x₁}, Paired ρ c p.job d.period v h₁ (aged d k e) num x₁ → x₁.phase = x.phase →
      x₁.loaded = x.loaded → Afterwards ρ c p d out v h k num x (.Finalize n resp now) e (some (0, .Fail why, h₁, p.record))
        ((((0, some (.error why)), (false, false), x₁, c.sessions.length), c.keys.length, out n.val), c) := by
    intro why nv h₁ x₁ t₁ ph ld
    have nt : p.note v h.key_ref (.Finalize n resp now) (.Fail why) = p.job := by cases why <;> first | rfl | exact (nv rfl).elim
    obtain ⟨A, B⟩ := kept (n := n) (up := 0) (s := 0) (rc := p.record) (d' := { d with link := update d.link v (some (some (aged d k e))) })
      a t₁ rfl rfl rfl rfl a.record rfl le_rfl t₁.obj.wf rfl rfl (.inl rfl) x.loaded ld.symm
    refine ⟨_, _, _, _, aged d k e, rfl, rfl, ?_⟩
    simp only [nt, act_stay, jobOf]
    exact ⟨A, trivial, by unfold aged; split <;> rfl, trivial, B, fun _ _ _ _ _ => trivial, trivial, trivial, grows ph Grows.refl⟩
  cases rr : e.read
  · have : ∀ G, ∃ G', val (begin I Bridge.once h (if e.read then some p.record else none) (.Finalize n resp p.clock) G) =
        some (.End (.Fail .Store), h, G') := fun G => by
      obtain ⟨s, h', G', rec, eb, -, rd, z⟩ := bg G
      have rd := a.read rd
      simp only [rr, Bool.false_eq_true, if_false] at rd; subst rd
      obtain ⟨rfl, rfl, rfl⟩ := z; exact ⟨_, eb⟩
    simp only [given, run_const this, finish, rr, Shipped.serve, Ideal.see, jobOf, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp, Functor.map_map, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    exact Lift.pure ⟨stay .Store nofun (by simpa only [aged, rr, Bool.false_and, Bool.false_eq_true, if_false] using t) rfl rfl, rfl⟩
  have ag : aged d k e = if k.era < d.period then { k with era := d.period, due := 0 } else k := by simp [aged, rr]
  obtain ⟨s, h', G', rec, eb, w', rd, z⟩ := bg none
  have rd := a.read rd
  simp only [rr, if_true] at rd
  obtain ⟨z₀, rfl, hz⟩ := rd
  obtain ⟨y, h₁, rn, ct⟩ := z
  obtain ⟨yp, yc, er, e₁, t₁⟩ := t.renew a hz rn
  rw [← ag] at t₁
  have all : ∀ G, ∃ G', val (begin I Bridge.once h (if e.read then some p.record else none) (.Finalize n resp p.clock) G) =
      some (s, h', G') := fun G => by
    obtain ⟨s₂, h₂, G₂, rec, eb₂, -, rd, z⟩ := bg G
    have rd := a.read rd
    simp only [rr, if_true] at rd
    obtain ⟨z₁, rfl, hz₁⟩ := rd
    obtain ⟨y₂, h₃, rn₂, ct₂⟩ := z
    obtain ⟨yp₂, yc₂, -⟩ := t.renew a hz₁ rn₂
    obtain rfl : y₂ = y := by
      cases y₂; cases y
      exact congrArg₂ _ (UScalar.eq_of_val_eq (yp₂.trans yp.symm)) (UScalar.eq_of_val_eq (yc₂.trans yc.symm))
    obtain rfl : h₃ = h₁ := rn₂.2.trans rn.2.symm
    refine ⟨G₂, eb₂.trans ?_⟩
    simp only [Counts] at ct ct₂
    split_ifs at ct ct₂
    iterate 2 rw [ct.1, ct.2.1, ct₂.1, ct₂.2.1]
    obtain ⟨m, a₁, b₁, f₁, f₂, f₃, rfl, rfl, -⟩ := ct
    obtain ⟨m', a₂, b₂, g₁, g₂, g₃, rfl, rfl, -⟩ := ct₂
    rw [UScalar.eq_of_val_eq (g₁.trans f₁.symm), show a₂ = a₁ from alloc.vec.Vec.ext _ _ (g₂.trans f₂.symm),
      show b₂ = b₁ from alloc.vec.Vec.ext _ _ (g₃.trans f₃.symm)]
  generalize hx : (if k.era < d.period then { x with spent := 0 } else x) = x₁ at t₁
  have ph : x₁.phase = x.phase := by subst hx; split <;> rfl
  have ld : x₁.loaded = x.loaded := by subst hx; split <;> rfl
  have o₁ := t₁.obj
  have spn : Spent h₁ y ↔ ((!decide (d.count.val < g.limit.val)) = true ∨ g.burst.val ≤ x₁.spent) := by
    simp [Spent, o₁.same.2.2.1, o₁.same.2.2.2.1, yc, o₁.spent]
  simp only [given, run_const all, rr, Shipped.serve, Ideal.see, jobOf, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp, Functor.map_map, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, decide_eq_true_eq, hx, o₁.isSent, ← spn]
  simp only [Counts] at ct
  split_ifs at ct with c₁ c₂
  · obtain ⟨rfl, rfl, -⟩ := ct
    simp only [finish, c₁, Option.isSome_none, Shipped.serve, Ideal.see, jobOf, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp, Functor.map_map, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    exact Lift.pure ⟨stay .Unknown nofun t₁ ph ld, rfl⟩
  · obtain ⟨rfl, rfl, -⟩ := ct
    simp only [finish, Option.isSome_iff_ne_none.2 c₁, c₂, Shipped.serve, Ideal.see, jobOf, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp, Functor.map_map, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    exact Lift.pure ⟨stay .Limit nofun t₁ ph ld, rfl⟩
  obtain ⟨m, a₁, b₁, f₁, f₂, f₃, rfl, rfl, -⟩ := ct
  obtain ⟨j, r, tg, z⟩ : ∃ j r t, x₁.phase n.val = .sent j r t := by
    have := o₁.isSent n; rw [Option.isSome_iff_ne_none.2 c₁] at this
    revert this; cases x₁.phase n.val <;> simp [Phase.isSent]
  obtain ⟨jb, κ, ac, σ, jx, kx, cs, rs⟩ := o₁.sent n _ _ _ z
  have zj : d.job n.val = .sent v r tg := by rw [a.job, (t₁.jobs _ _ _).2 ⟨_, z⟩]; rfl
  have room : d.count.val < g.limit.val ∧ x₁.spent < g.burst.val := by
    have := mt spn.2 c₂
    simpa only [not_or, Bool.not_eq_true', decide_eq_false_iff_not, not_not, not_le] using this
  have du := t₁.due
  have go := fun ok => act_go (resp := resp) (now := now) (k := k) ok zj rr room.1 (du.trans_lt room.2)
  have er' : h₁.era.val = (aged d k e).era * g.period.val := by
    rw [er, yp, ag]; have := t.era.1; split
    · rfl
    · rw [le_antisymm this (by omega)]
  have no : (aged d k e).no = k.no := by unfold aged; split <;> rfl
  have lim := ρ.limit
  have pb : y.period.val < 2 ^ 64 := y.period.hBounds
  have H₁ : Holds a₁.val (d.period * g.period.val) (d.count.val + 1) := ⟨.inr (by rw [f₂, yp, yc]), by omega, by omega⟩
  have H₀ : Holds b₁.val (d.period * g.period.val) d.count.val := ⟨.inr (by rw [f₃, yp, yc]), by omega, by omega⟩
  obtain ⟨yy, st, ef, rel⟩ := ρ.finalize κ jb.state σ resp.deref rs
  obtain ⟨⟨s₂, h₂⟩, r₂, w₂, z₂⟩ := WP.spec_imp_exists (O.resume _ e.first.saved w' (by
    rintro _ _ _ j' k' ⟨⟩ - q₁ q₂; cases jx.symm.trans q₁; cases kx.symm.trans q₂; exact ⟨_, ef⟩))
  have one₁ : ∀ a a' j, Sent x₁ a j → Sent x₁ a' j → a = a' := by simpa only [Sent, ph] using one
  simp only [Option.isSome_iff_ne_none.2 c₁, c₂, Shipped.serve, Ideal.see, jobOf, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp, Functor.map_map, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
  cases sv : e.first.saved <;> simp only [Resumes, sv] at z₂ r₂
  · obtain ⟨rfl, rfl⟩ := z₂
    simp only [finish, sv, r₂, val_ok, Option.bind_some, Option.map_some, Shipped.serve, Ideal.see, jobOf, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp, Functor.map_map, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := go false
    simp only [sv, Bool.false_and, Bool.not_false, Bool.and_true, if_true, ← zj, update_eq_self] at g₃ g₄ g₅
    obtain ⟨A, B⟩ := kept (n := n) (s := 1) (rc := if e.first.wrote then a₁ else p.record) a t₁ g₁ g₂ g₅ g₄ (by
      rw [g₃]; cases e.first.wrote
      · exact a.record
      · exact ⟨_, _, H₁, room.1, le_rfl, by simp⟩) rfl (Bool.toNat_le _) w₂ (by rw [← o₁.calm]) f₁ (.inr er') x.loaded ld.symm
    exact Lift.pure ⟨⟨_, _, _, _, _, rfl, rfl, A, g₄, no, g₂, B, fun _ _ _ _ _ => .rfl, rfl, rfl, grows (x₁ := x₁) ph
      ⟨fun _ _ e => e, fun _ e => e, le_rfl, fun _ _ _ e => e, 0, fun _ _ e => .inl e⟩⟩, rfl⟩
  obtain ⟨j', k', y', st', h₃, q₁, q₂, ef', pt, z₂⟩ := z₂
  cases jx.symm.trans q₁; cases kx.symm.trans q₂
  cases Result.ok_injective (ef.symm.trans ef')
  have wr : e.first.wrote = true := by simp [Write.wrote, sv]
  have pt' : Puts h₁ n none { h₃ with spent := h₁.spent } := by
    refine ⟨?_, pt.2.1, pt.2.2⟩
    rw [pt.1, ← o₁.calm]
  have s₃ : h₃.spent = m := by rw [pt.1]
  simp only [Holder.simJob, z, Scheme.clients, cs, top_le_iff, ENat.natCast_ne_top, hM.hon, eval_bind, eval_pure, eval_map, bind_pure_map, Shipped.serve, Ideal.see, jobOf, pure_def, wrap_pure, wrap_map, wrap_call, turn, serve_map, serve_pure, serve_call, run_map, run_pure, PMF.pure_map, PMF.map_comp, Functor.map_map, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
  refine Lift.map_right (Lift.of_forall fun o₁' e₁' o' ho => ⟨?_, rfl⟩)
  obtain rfl := (PMF.mem_support_pure_iff ..).1 e₁'
  have rel := rel o' (by simpa only [bv_deref] using ho)
  obtain ⟨⟨lk, o'⟩, σ'⟩ := o'
  obtain rfl : _ = o' := rel
  have hs : ∀ j' y, j' ≠ j → c.sessions[j']? = some y → (c.sessions.set j (some (ac, σ')))[j']? = some y :=
    fun j' _ n e => (List.getElem?_set_ne n.symm).trans e
  cases yy with
  | Err er =>
    obtain ⟨rfl, rfl⟩ := z₂
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := go false
    simp only [sv, wr, Bool.and_false, Bool.false_and, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_eq_true, if_false,
      Bool.toNat_true] at g₃ g₄ g₅
    simp only [finish, sv, wr, r₂, val_ok, Option.bind_some, Function.comp_apply, okOf, Option.map_none, Option.map_some,
      Option.isSome_none, Bool.false_and, Bool.false_eq_true, if_false, if_true]
    have E := fun c' hk hv ln hs => ended (c' := c') (st := .over) (s := 1) (rc := a₁) (y := out n.val) a t₁ z one₁ nofun nofun g₁ g₂ g₅ g₄ (g₃ ▸ H₁) rfl le_rfl
      w₂ pt' rfl (s₃ ▸ f₁) er' x.loaded ld.symm hk hv ln hs rfl
    have ⟨A, _, C, _⟩ := E c rfl rfl rfl fun _ _ _ e => e
    exact ⟨_, _, _, _, _, rfl, rfl, A, g₄, no, g₂, (E _ (by rfl) (by rfl) (by simp) (by exact hs)).2.1, C, rfl, by simp,
      grows ph (E _ (by rfl) (by rfl) (by simp) (by exact hs)).2.2.2⟩
  | Ok ys =>
    obtain ⟨rfl, rfl⟩ := z₂
    obtain ⟨⟨s₄, h₄⟩, r₄, w₄, z₄⟩ := WP.spec_imp_exists (O.resume _ e.second.saved w₂ nofun)
    have wt₃ : h₃.wait = .Nothing := by rw [pt.1]
    obtain ⟨rfl, e₄, sp₄⟩ : s₄ = .End (.Outputs ys) ∧ h₄ = { h₃ with spent := h₄.spent } ∧
        h₄.spent.val = h₁.spent.val + (!e.second.saved).toNat := by
      cases s₂ : e.second.saved <;> simp only [Resumes, s₂] at z₄
      · obtain ⟨rfl, rfl⟩ := z₄; exact ⟨rfl, by rw [← wt₃], s₃ ▸ f₁⟩
      · obtain ⟨rfl, m', f, rfl⟩ := z₄; exact ⟨rfl, by rw [← wt₃], by rw [s₃] at f; simp; omega⟩
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := go true
    simp only [sv, wr, Bool.true_and, Bool.not_true, Bool.and_true, Bool.false_eq_true, if_false, if_true] at g₃ g₄ g₅
    have nt : p.note v h.key_ref (.Finalize n resp now) (.Outputs ys) =
        update p.job n.val (.got r tg (ys.val.map (bytesV ·.val))) := by
      simp only [Client.note, (t₁.jobs _ _ _).2 ⟨_, z⟩]
    simp only [finish, sv, wr, r₂, r₄, val_ok, Option.bind_some, Function.comp_apply, okOf, Option.map_some,
      Option.isSome_some, Bool.true_and, if_true]
    have E := fun c' hk hv ln hs => ended (c' := c')
      (x' := { x₁ with phase := update x₁.phase n.val .over, spent := if e.second.saved then x₁.spent else x₁.spent + 1 }) (st := .got r tg (ys.val.map (bytesV ·.val))) (s := (!e.second.saved).toNat)
      (rc := if e.second.wrote then b₁ else a₁) (y := ys.val.map (bytesV ·.val)) a t₁ z one₁ nofun (by rintro _ _ _ ⟨⟩; rfl) g₁ g₂ g₅ g₄
      (by rw [g₃]; cases e.second.wrote; exacts [H₁, H₀]) rfl (by unfold Write.wrote; cases e.second.saved <;> cases e.second.took <;> simp)
      w₄ pt' e₄ sp₄ er' x.loaded ld.symm hk hv ln hs (by cases e.second.saved <;> rfl)
    rw [← nt] at E
    have ⟨A, _, C, _⟩ := E c rfl rfl rfl fun _ _ _ e => e
    exact ⟨_, _, _, _, _, rfl, rfl, A, g₄, no, g₂, (E _ (by rfl) (by rfl) (by simp) (by exact hs)).2.1, C, rfl, by simp,
      grows ph (E _ (by rfl) (by rfl) (by simp) (by exact hs)).2.2.2⟩

end Sylvanite.Ind.Shipped
