import Gyre.Records.Witness.Key
import Gyre.Reshare.Proof.PickTrue
/-! # An honest run moves a key to another record -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext)
open Gyre.Reshare (Committee program size slice gift)
open Gyre.Reshare.Witness (honest mem_honest)
open Gyre.Keyed (Key)
variable {p : Setup} {π : Primitives} {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π} {b : Book p.N π}
  {s : State p π}

theorem bare_com (a : Label p π) : a.bare.com = a.record.com := by cases a <;> rfl
theorem size_eq (B : Bat p π) : size (B.job.task, B.M) B.D = B.sid.rows * (#B.D - B.job.com.f) := by
  have : B.job.task.com = B.job.com := by cases B.job <;> first | rfl | exact bare_com _
  rw [Reshare.size, this]; rfl
theorem Room.size {job : Job p π} {X slot key r v} (h : Room job.com r v) (e : ∃ k, job.rows = Nat.pair r k) :
    v ≤ size ((whole job s X slot key).job.task, (whole job s X slot key).M) (whole job s X slot key).D := by
  obtain ⟨k, e⟩ := e
  rw [size_eq]
  simpa only [Batch.rows, Reshare.rowsOf, Job.task, e] using h k _
theorem Holds.keyed {c : Cfg w Γ H E} {name K} (h : Holds c name K) {job : Job p π} (e : job.name = some name) (X slot) :
    (whole job s X slot K).Keyed c.s := by
  have : job.com = name.record.com := by cases job <;> cases e <;> rfl
  exact ⟨this ▸ h.low, fun x => by simp [e] at x, fun n hn j hj => by
    obtain rfl : name = n := Option.some.inj (e.symm.trans hn)
    simp only [this] at hj ⊢; exact h.stored j hj⟩
/-- The parcels of giver `i`: the share for each newcomer, under the stream of their link. -/
def Scene.parcels (w : Scene p π) (σ : Drawn p π) (sid : Batch p π) (V : Script p π) (R : Record p π) (i : Party p)
    (share : Party p → Vec 5 Fq) : Parcels p π := fun j => if j ∈ R.com.members then
  let e := w.toward σ i sid.1.purpose (R.keys j)
  some (e.1, fun k => share j k + nth (w.g (.give e.2 e.1 sid V i j)) k) else none
theorem step_gift {n U sd j} (h : s.procs[n]? = some (B.proc w U sd j)) (hj : j ∉ p.C) (ok : B.job.com.Ok)
    (mem : j ∈ B.job.com.members) (hσ : s.seeds = B.σ) {old R r}
    (hk : B.job = .reshare old R r) (shown : ∀ l ∈ R.com.members, ∀ a, (w.z.kem a).1 = R.keys l → a ∈ b.shown) {v k l}
    (hp : place Γ H E s (B.proc w U sd j) = (.tell v k, l)) :
    let V : Script p π := ⟨B.D, B.heads w, U⟩
    let a := w.parcels B.σ B.sid V R j fun l k => (slice v l).getD k 0
    Ends w b (fun y b' => Moved {B.job} s n (B.proc w (U ++ [.told]) (fun i => .shares V [] :: sd i) j) [] y.2 ∧
      y.1.parcels = a ∧ Signed w b' j (.gift B.sid V a) ∧ ∃ k, (B.sid, V, k) ∈ y.2.first) (drive w.enc Γ H E (.release n) s) := by
  intro V a
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  show Ends w b _ (match B.job with | .reshare _ R _ => _ | _ => _)
  split
  swap; · rename_i e; exact (e _ _ _ hk).elim
  rename_i e
  obtain ⟨-, rfl, -⟩ := Job.reshare.inj (hk.symm.trans e)
  let links (l : Party p) := if l ∈ R.com.members then some (w.toward B.σ j B.job.purpose (R.keys l)) else none
  refine Gives.bind (a := some links) ((Gives.each (v := links) fun l => ?_).map (if_neg fun ⟨l, hl, e⟩ => by simp [links, hl] at e)) ?_
  · simp only [links, hσ]; split
    · exact gives_linkTo (B.job.purpose_com ▸ ok) (B.job.purpose_com ▸ mem) _ (shown l ‹_›)
    · exact Gives.pure rfl
  refine Ends.bind (Q := fun o b' => o.parcels = a ∧ Signed w b' j (.gift B.sid V a)) ((Gives.each (v := a) fun l => ?_).bind
    ((ends_sign hj _).bind fun _ _ _ x => Ends.pure fun _ l => ⟨rfl, x.2.mono l⟩)) fun o _ _ x => Ends.pure fun _ l => ⟨?_, x.1, x.2.mono l, ?_⟩
  · simp only [links, a, Scene.parcels]; split
    · exact (gives_ask _).map rfl
    · exact Gives.pure rfl
  · dsimp only; split
    exacts [moved_set .., moved_mark ..]
  · dsimp only; split
    exacts [‹_›, ⟨0, List.mem_cons_self⟩]
/-- A newcomer stores the value at 0 of the polynomials on which the shares of the givers `D` lie, if their signatures pass. -/
theorem step_receive (hs : Seeded w s.seeds b) {old R r M V σ j} (hσ : Seeded w σ b) (new : Listed w σ b (some old, R.label, R.com) R)
    (pre : σ <+: s.seeds) (hj : j ∈ honest R.com) (ok : old.record.com.Ok) (fit : old.record.com.Fit) {D : Finset (Party p)}
    (hD : D ⊆ old.record.com.members) (many : 2 * old.record.com.f + 1 ≤ #D) {Q : Party p → Fin (5 * 256) → Fq[X]}
    (deg : ∀ k, (Q j k).natDegree ≤ old.record.com.f) :
    let sid : Batch p π := (.reshare old R r, M)
    let a (i : Party p) := w.parcels σ sid V R i fun l k => (Q l k).eval (old.record.com.point i)
    (∀ i ∈ D, Gives w b (signedBy w.enc i (.gift sid V (a i)) (some (w.on i (.gift sid V (a i))))) True) →
    Gives w b (drive w.enc Γ H E (.receive j sid V (w.links (some old, R.label, R.com) R)
      fun i => if i ∈ D then some (a i, w.on i (.gift sid V (a i))) else none) s)
      ({ stored := true }, { s with disk := s.disk ++ [(j, .moved old R r M V, fun k => (Q j k).eval 0)] }) := by
  intro sid a signed
  obtain ⟨hm, hc⟩ := mem_honest.1 hj
  have mem := new.drawn j hm hc
  obtain ⟨n, hn⟩ := List.getElem?_of_mem mem
  obtain ⟨lt, key, -⟩ := hσ n _ hn
  let got (i : Party p) := if i ∈ D then some (List.ofFn fun k => (Q j k).eval (old.record.com.point i)) else none
  unfold drive
  refine Gives.bind (a := some got) ?_ (Gives.pure ?_)
  · simp only [arrive, sid, hs.slot_eq (pre.subset mem) key.symm]
    refine new.checks.bind ?_
    rw [if_pos ⟨hm, ok, fit, trivial⟩]
    refine (Gives.each fun i => ?_).map rfl
    by_cases c : i ∈ D; swap; · simp only [got, if_neg c]; exact Gives.pure rfl
    simp only [got, if_pos c]
    refine (signed i c).bind ?_
    have o := hσ.opens i mem (u := old.purpose) (.inr rfl) key.symm
    simp only [show i ∈ (Job.reshare old R r).com.members from hD c, and_self, decide_true, a, Scene.parcels, if_pos hm]
    have o' : Gives w b (use (.decaps ⟨n, lt⟩ (w.toward σ i old.purpose (R.keys j)).1)) (w.toward σ i old.purpose (R.keys j)).2 :=
      o ▸ gives_decaps _ _
    exact o'.bind ((gives_ask _).bind (Gives.pure (congrArg some (congrArg List.ofFn (funext fun k => add_sub_cancel_right ..)))))
  · have e : ({i | (got i).isSome} : Finset (Party p)) = D := by
      ext i; by_cases c : i ∈ D <;> simp [got, c, -List.ofFn_succ]
    simp only [sid, e]
    rw [Reshare.pick_true ok hD Subset.rfl many (by simp) deg fun i hi k => by
      simp only [got, if_pos hi, Option.getD_some]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2), List.getElem_ofFn]]
    rfl

/-- The polynomial, in the point of the old committee, whose value at 0 is the share of newcomer `j`. -/
def gifted (K : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (new : Committee p) (j : Party p) (k : Fin (5 * 256)) : Fq[X] :=
  K k + ∑ e ∈ range new.f, new.point j ^ (e + 1) • τ (1280 * e + k)
/-- The sharing in the new committee. -/
def renewed (K : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (f : ℕ) : Vec 5 Fq[X] := fun k =>
  C ((K k).eval 0) + ∑ e ∈ range f, monomial (e + 1) ((τ (1280 * e + k)).eval 0)
theorem renewed_spec (K : Vec 5 Fq[X]) (τ) (new : Committee p) (k) : (renewed K τ new.f k).natDegree ≤ new.f ∧
    (renewed K τ new.f k).eval 0 = (K k).eval 0 ∧ ∀ j, (renewed K τ new.f k).eval (new.point j) = (gifted K τ new j k).eval 0 := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun e he =>
    (natDegree_monomial_le _).trans (mem_range.1 he))), by simp [renewed, eval_finsetSum], fun j => ?_⟩
  simp only [renewed, gifted, eval_add, eval_C, eval_finsetSum, eval_monomial, eval_smul, smul_eq_mul]
  exact congrArg _ (sum_congr rfl fun e _ => mul_comm _ _)
variable (G : Γ.Good) {c : Cfg w Γ H E} {name : Label p π} {K : Vec 5 Fq[X]}
include G
/-- The honest holders run a resharing and send their parcels. -/
theorem Holds.gives (h : Holds c name K) (R : Record p π) (r : ℕ) {X} (q : Quorum name.record.com X)
    (new : Listed w c.s.seeds c.b (some name, R.label, R.com) R) (room : Room name.record.com r (1280 * R.com.f))
    (hl : c.s.procs.length + #(honest name.record.com) ≤ p.procs) :
    ∃ c' V τ, let sid : Batch p π := (.reshare name R r, listing name.record.com c.s.procs.length X)
      let a (i : Party p) := w.parcels c.s.seeds sid V R i fun l k => (gifted K τ R.com l k).eval (name.record.com.point i)
      After (8 * #(honest name.record.com)) {sid.1} c c' ∧ c'.s.seeds = c.s.seeds ∧ c'.s.disk = c.s.disk ∧
      c'.s.procs.length = c.s.procs.length + #(honest name.record.com) ∧ (∀ l k, (gifted K τ R.com l k).natDegree ≤ name.record.com.f) ∧
      ∀ i ∈ honest name.record.com, Signed w c'.b i (.gift sid V (a i)) ∧ (∃ k, (sid, V, k) ∈ c'.s.first) ∧
        ∃ n o, (.release n, o) ∈ c'.log ∧ o.parcels = a i := by
  obtain ⟨slot, c₀, a₀, ok, s₀, d₀, n₀, at₀⟩ := begin c (.reshare name R r) q K h.seeded h.listed (fun x hx => by cases hx; exact new) hl
    fun n hn i hi => by cases hn; rw [h.stored i hi]; rfl
  set B := whole (.reshare name R r) c.s X slot K
  have kk : B.Keyed c₀.s := (h.keyed rfl X slot).mono a₀
  have hn : 1280 * R.com.f ≤ size (B.job.task, B.M) B.D := Room.size (job := .reshare name R r) room ⟨_, rfl⟩
  have e₀ : (B.plan w Γ H E []).1 = Reshare.moveRest (Reshare.gifts R.com K (B.tape w)) := if_pos hn
  obtain ⟨c₁, sd₁, y₁, d₁⟩ := all_echo G ok kk at₀ e₀
  obtain ⟨c₂, sd₂, y₂, d₂⟩ := all_echo G (ok.mono y₁.after.book) (kk.mono y₁.after) y₁.here (by rw [plan_snoc, e₀]; rfl)
  have y := y₁.trans y₂
  have e₂ : (B.plan w Γ H E ([] ++ [.echoed] ++ [.echoed])).1 = _ := congrArg Prod.fst (Reshare.tell_run K (B.tape w) name.bare hn)
  let V : Script p π := ⟨B.D, B.heads w, [] ++ [.echoed] ++ [.echoed]⟩
  let a (i : Party p) := w.parcels c.s.seeds B.sid V R i fun l k => (gifted K (B.tape w) R.com l k).eval (name.record.com.point i)
  obtain ⟨c₃, y₃, d₃, q₃⟩ := group (fun _ => rfl) (fun j => .release (B.num j)) nofun (fun _ => [])
    (fun j o s b => o.parcels = a j ∧ Signed w b j (.gift B.sid V (a j)) ∧ ∃ k, (B.sid, V, k) ∈ s.first)
    (fun _ _ _ _ _ x z => ⟨z.1, z.2.1.mono x.book, z.2.2.imp fun _ u => x.old u⟩) y₂.here fun j hj _ c' x sd e => by
      have := step_gift e (ok.honest j hj) ok.listed.ok (ok.members j (ok.dealers j hj)) (sd.trans (y.seeds.trans s₀)) rfl
        (new.mono (List.prefix_refl _) ((a₀.trans y.after).trans x).book).shown (place_is G kk (y.after.trans x) hj e₂ _)
      simp only [Reshare.slice_gift] at this
      exact this
  have all := a₀.trans (y.trans y₃).after
  refine ⟨c₃, V, B.tape w, all.mono (by change 3 * #B.D + (2 * #B.D + 2 * #B.D + #B.D) ≤ 8 * #B.D; omega), (y.trans y₃).seeds.trans s₀,
    by rw [d₃, d₂, d₁, d₀, Keyed.Witness.flat_nil, List.append_nil], (y.trans y₃).count.trans n₀, fun l k => ?_, fun i hi => ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le (h.low k) (natDegree_sum_le_of_forall_le _ _ fun e _ =>
      (natDegree_smul_le _ _).trans (tape_low (B := B) _)))
  · obtain ⟨o, lg, z⟩ := q₃ i hi
    exact ⟨z.2.1, z.2.2, _, o, lg, z.1⟩
/-- They move the key to the new record, whose honest members then hold it. -/
theorem Holds.moves (h : Holds c name K) (R : Record p π) (r : ℕ) {X} (q : Quorum name.record.com X) (fit : name.record.com.Fit)
    (new : Listed w c.s.seeds c.b (some name, R.label, R.com) R) (room : Room name.record.com r (1280 * R.com.f))
    (hl : c.s.procs.length + #(honest name.record.com) ≤ p.procs) (hd : ∀ x ∈ c.s.disk, x.2.1 = name) :
    ∃ c' M V K', After (8 * #(honest name.record.com) + #(honest R.com)) {.reshare name R r} c c' ∧ Holds c' (.moved name R r M V) K' ∧
      c'.s.seeds = c.s.seeds ∧ c'.s.procs.length = c.s.procs.length + #(honest name.record.com) ∧ ∀ k, (K' k).eval 0 = (K k).eval 0 := by
  obtain ⟨c₁, V, τ, a₁, s₁, d₁, n₁, deg, sent⟩ := h.gives G R r q new room hl
  set M := listing name.record.com c.s.procs.length X
  have all : ∀ L : List (Party p), (∀ j ∈ L, j ∈ honest R.com) → ∃ c', After L.length {.reshare name R r} c₁ c' ∧ c'.s.seeds = c₁.s.seeds ∧
      c'.s.procs = c₁.s.procs ∧ c'.s.disk = c₁.s.disk ++ L.map fun j => (j, .moved name R r M V, fun k => (gifted K τ R.com j k).eval 0) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => exact fun _ => ⟨c₁, .refl _, rfl, rfl, by simp⟩
    | append_singleton L j ih =>
      intro hL
      obtain ⟨c₂, a₂, s₂, p₂, d₂⟩ := ih fun i hi => hL i (by simp [hi])
      have l := (a₁.trans a₂).book
      obtain ⟨c₃, -, a₃, -, e⟩ := c₂.move (T := {.reshare name R r}) (.receive ..) nofun (P := fun _ s _ => s = { c₂.s with
          disk := c₂.s.disk ++ [(j, .moved name R r M V, fun k => (gifted K τ R.com j k).eval 0)] })
        ((step_receive ((s₂.trans s₁).symm ▸ h.seeded.mono l) (h.seeded.mono l) (new.mono (List.prefix_refl _) l) (a₁.trans a₂).seeds
          (hL j (by simp)) h.listed.ok fit sdiff_subset (h.listed.ok.2.1.trans q.quorum) (deg j) fun i hi => gives_signed ((sent i hi).1.mono a₂.book)).imp
          fun y _ _ x => by rw [x]; exact ⟨⟨List.prefix_append .., List.prefix_refl _, fun _ h => h, fun _ h => .inl h⟩, rfl⟩)
      exact ⟨c₃, by simpa using a₂.trans a₃, by rw [e, s₂], by rw [e, p₂], by simp [e, d₂]⟩
  obtain ⟨c₂, a₂, s₂, p₂, d₂⟩ := all (honest R.com).toList fun j hj => mem_toList.1 hj
  have a := a₁.trans a₂
  refine ⟨c₂, M, V, renewed K τ R.com.f, by simpa using a, ⟨(s₂.trans s₁).symm ▸ h.seeded.mono a.book, new.mono a.seeds a.book,
    fun k => (renewed_spec K τ R.com k).1, fun j hj => stored_eq ?_ fun v hv => ?_⟩, s₂.trans s₁, by rw [p₂, n₁],
    fun k => (renewed_spec K τ R.com k).2.1⟩
  · rw [d₂]
    exact List.mem_append_right _ (List.mem_map.2 ⟨j, mem_toList.2 hj, by simp only [Label.record, (renewed_spec K τ R.com _).2.2]⟩)
  · rw [d₂, d₁] at hv
    rcases List.mem_append.1 hv with hv | hv
    · simpa [Label.depth] using congrArg Label.depth (hd _ hv)
    · obtain ⟨i, -, e⟩ := List.mem_map.1 hv
      cases e; simp only [Label.record, (renewed_spec K τ R.com _).2.2]
end Gyre.Records.Witness
