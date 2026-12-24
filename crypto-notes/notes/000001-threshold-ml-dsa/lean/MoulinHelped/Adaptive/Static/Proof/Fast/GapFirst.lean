-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapFirst`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapFirstBase
import MoulinHelped.Adaptive.Static.Proof.Simulation.WellBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Box boxL boxR)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Box G}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

theorem sameOn_of {o o' : OutputShares} (h : ∀ x, x ≠ .pad → x ≠ .wideMask → o x = o' x) : SameOn o o' :=
  ⟨h .macKeys nofun nofun, h .key nofun nofun, fun τ => ⟨h (.nonce τ) nofun nofun, h (.cross τ) nofun nofun, h (.noise τ) nofun nofun⟩⟩
variable (hG : G.Ok) (W : Well w₀ g s ds) (torn : ¬ s.Torn) (same : w.committed = w₀.committed) {S key K} (ht : a.transcript.task = .batch S key K)
  (ready : ∀ aim π, Ready (w.with I (w.added a κ aim π)) g s (ds ++ [w.due a κ s]) a κ I)
include hG W torn same ht ready
theorem lowered_first {o : OutputShares} (bare : o .macKeys = 0) (u : Vals) : let aim := update o .macKeys (cut a.transcript.task.macCount u)
    ∃ c : Table G, ∀ π : Table G, Lowered g s (crowdAt (w.with I (w.added a κ aim (π + c))) ds.length (w.due a κ s)) key u
      fun j => w.added a κ aim (π + c) j - w.added a κ o π j := by
  intro aim
  let D := w.due a κ s
  let C (π : Table G) := crowdAt (w.with I (w.added a κ aim π)) ds.length D
  have len : ds.length = w.committed.length := same ▸ W.owes.length_eq
  have mem (π) : C π ∈ (w.with I (w.added a κ aim π)).crowds (ds ++ [D]) := crowds_add len .. ▸ List.mem_concat_self
  have ct (π) : (C π).t = a.transcript.task.afterCommit := Transcript.after_t _
  have nw : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have out (j : Party G) : j ∉ a.transcript.task.receivers := nw ▸ notMem_empty j
  obtain ⟨K', hb, -⟩ := Task.after_batch ht
  have ok : a.transcript.task.afterCommit.Ok := ct 0 ▸ (ready aim 0).well.tidy.ok (crowd_get (mem 0))
  have add (x π j) : w.added a κ x π j = vanishing a.transcript.task.committee j • (x - w.secrets a κ) + Pi.single .pad (latePad a.transcript.task π j) := by
    rw [added_old (out j)]; congr 1; funext n; rw [ht]; rfl
  have E (π j) : (C π).E j = update (D.raw j + w.added a κ aim π j) .key (cut (2944, 1280) (D.key j)) := by
    show fill D.base.afterCommit.task j _ (_ + (w.with I _).committed[ds.length]?.elim 0 _) = _
    rw [len, World.with, List.getElem?_concat_length, show D.base.afterCommit.task = _ from (ct π).trans hb]; rfl
  have alike (π j) (x : Output) (hx : x ≠ .pad) : (C π).E j x = (C 0).E j x := by
    rw [E, E]
    by_cases e : x = .key
    · subst e; rw [update_self, update_self]
    · simp only [update_of_ne e, add, Pi.add_apply, Pi.single_eq_of_ne hx]
  have tot (π) (x : Output) (hx : x ≠ .pad) : (C π).tot x = (C 0).tot x := total_congr fun j _ => alike π j x hx
  have pool (π) : (C π).pool g key = (C 0).pool g key := by rw [Crowd.pool, Crowd.diff, tot π .key nofun, tot π .keyMask nofun]; rfl
  have okay : a.transcript.task.Ok := (List.forall₂_iff_get.1 (ready aim 0).well.owes).2 ds.length (by simp) (by simp [World.with, len]) |>.2.ok |>
    fun h => by simpa [due_t] using h
  have guard : (C 0).tot .macKeys = cut a.transcript.task.macCount u := by
    rw [Crowd.tot, ct, Task.after_old, Task.after_f]
    refine (total_aimed (w := w) (κ := κ) (s := s) hG okay nw (aim := aim) (x := .macKeys) nofun fun j _ => ?_).trans (update_self ..)
    rw [E, update_of_ne (by nofun), add]; simp [D]
  obtain ⟨c, fit⟩ := (ready aim 0).well.fits _ (mem 0) (by rw [ct, hb])
  rw [ct] at fit
  have stored (j) (hj : j ∈ a.transcript.task.afterCommit.parties \ G.corrupt) : (j, key, D.key j) ∈ s.stored := by
    have := ((ready aim 0).well.keys ds.length D List.getElem?_concat_length).1 j
    rw [show D.base.afterCommit.task = _ from ct 0] at this
    exact Up.share_mem (.inl ⟨K', hb⟩) (mem_sdiff.1 hj).1 (this hj)
  obtain ⟨i, hi⟩ := honest_nonempty hG ok
  obtain ⟨_, -, agree⟩ := not_not.1 fun h => torn ⟨key.keyNo, h⟩
  obtain ⟨ck, -, hck⟩ := agree _ (stored i hi) rfl
  have home : a.transcript.task.afterCommit.committee = key.committee := by rw [hb]; rfl
  let c' (k : ℕ) : OutputShares := update (c k) .key (ck k)
  have lies (j) (hj : j ∈ a.transcript.task.afterCommit.parties \ G.corrupt) (x : Output) (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) :
      (C 0).E j x = curve a.transcript.task.afterCommit.f (c' · x) (G.point j) := by
    by_cases e : x = .key
    · subst e
      simp only [c', update_self]
      rw [E, update_self, Task.f, home]
      exact hck j (mem_sdiff.2 ⟨home ▸ ok.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) _ (stored j hj)
    · simp only [c', update_of_ne e]; exact fit j hj x h1 h2 e
  have nw' : a.transcript.task.afterCommit.receivers = ∅ := (Task.after_new _).trans nw
  have zero (x : Output) (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) : (C 0).tot x = c' 0 x := by
    rw [Crowd.tot, ct]
    exact total_on hG ok.1 (honest_count hG ok.1 (f_bounds hG ok nw').2) fun j hj => lies j hj x h1 h2
  let t := a.transcript.task.afterCommit; let q := (C 0).pool g key; let σ : OutputShares := Pi.single .macKeys (cut a.transcript.task.macCount u)
  have sub : t.dealers.toFinset \ G.corrupt ⊆ t.parties \ G.corrupt := sdiff_subset_sdiff (dealers_subset _) subset_rfl
  have sum := terms_gap q hG ok nw' sub sdiff_disjoint (c := c') (E := (C 0).E)
    (fun j hj => sameOn_of fun x h1 h2 => (lies j (sub hj) x h1 h2).trans (curve_at ..).symm) σ
  rw [deposited_zero _ (o := c' 0 - σ) (by rw [Pi.sub_apply, ← zero .macKeys nofun nofun, guard]; simp [σ]), sub_zero,
    ← deposited_congr q (o := (C 0).tot) (sameOn_of zero)] at sum
  obtain ⟨h', lead⟩ := min_of_nonempty (keepers_card hG ok hb).2.2.2
  let y (j : Party G) : Vals := if t.IsSpender j then depositProducts t q (C 0).tot else 0
  have ys : ∑ j ∈ t.parties \ G.corrupt, y j = depositProducts t q (C 0).tot := (sum_eq_single_of_mem h'
    (sdiff_subset_sdiff (Task.keepers_old _) subset_rfl (mem_of_min lead))
    fun j _ ne => if_neg fun c => ne (WithTop.coe_injective (Eq.trans c.symm lead))).trans (if_pos lead)
  obtain ⟨sh, -, hsh⟩ := padOn_zero sdiff_disjoint ⟨i, hi⟩ (fun j => y j - weightIn t.dealers.toFinset j •
    (depositProducts t q ((C 0).E j) - depositProducts t q ((C 0).E j - vanishing t.committee j • σ))) (by rw [sum_sub_distrib, ys, sum, sub_self])
  refine ⟨sh, fun π => ?_⟩
  have gap (j) : w.added a κ aim (π + sh) j - w.added a κ o π j =
      vanishing t.committee j • σ + Pi.single .pad (latePad a.transcript.task (π + sh) j - latePad a.transcript.task π j) := by
    have : aim - o = σ := funext fun x => by
      by_cases e : x = .macKeys
      · subst e; simp [aim, σ, bare]
      · simp [aim, σ, e]
    rw [add, add, Pi.single_sub, ← this, show t.committee = a.transcript.task.committee from Task.after_home _, smul_sub, smul_sub, smul_sub]; abel
  have off (j) (x : Output) (hx : x ≠ .pad) : (w.added a κ aim (π + sh) j - w.added a κ o π j) x = (vanishing t.committee j • σ) x := by
    rw [gap, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
  have tg : (C (π + sh)).tot .macKeys = cut a.transcript.task.macCount u := (tot _ .macKeys nofun).trans guard
  show Lowered g s (C (π + sh)) key u _
  refine ⟨by rw [tg, ct, Task.after_guards], fun j x h1 _ => by rw [off j x h1, tg, ct], fun j => ?_, fun j hj => ?_⟩
  · rw [off j .part nofun, if_neg fun ⟨⟨x, hx, _, nx, _⟩, _⟩ => (run_lt W hx).ne nx]
    simp [σ]
  · rw [ct] at hj
    have e (x : Output) (hx : x ≠ .pad) : ((C (π + sh)).E j - (w.added a κ aim (π + sh) j - w.added a κ o π j)) x = ((C 0).E j - vanishing t.committee j • σ) x := by
      rw [Pi.sub_apply, alike _ j x hx, off j x hx]; rfl
    have tm : (C (π + sh)).term g j = depositShare t j q ((C (π + sh)).E j) := by
      rw [Crowd.term, ct]; split
      · rename_i e; obtain ⟨-, rfl, -⟩ := Task.batch.inj (hb.symm.trans e); rw [pool]
      · rename_i e; exact absurd hb (e _ _ _)
    rw [tm, products, ct, pool, term_moved (o' := (C 0).E j) (σ := vanishing t.committee j • σ) (y := y j)
      ⟨(Task.after_tries _).trans_le (ht ▸ (batch_tries okay ht).1), (keepers_card hG ok hb).2.2.1⟩
      (sameOn_of fun x h _ => alike _ j x h)
      (sameOn_of fun x h _ => e x h) (by
        rw [gap, Pi.add_apply, Pi.single_eq_same, latePad, latePad, ← Task.after_old, hsh π j hj, add_sub_cancel_left,
          Pi.smul_apply, show σ .pad = 0 from Pi.single_eq_of_ne (show Output.pad ≠ .macKeys from nofun) _, smul_zero, zero_add])]
    rw [deposited_congr q (o := (C (π + sh)).tot) (sameOn_of fun x h _ => tot _ x h)]
    simp only [y]
    split_ifs
    exacts [rfl, congrArg _ (map_zero (cutL _))]
omit hG W torn same ht ready

theorem firstly : Firstly := by
  intro G g w₀ w s ds p γ b b' a κ I hG W J torn ps _ _ ready Φ Φ' rel
  have same := ps.grows.passed
  have len : ds.length = w.committed.length := same ▸ W.owes.length_eq
  have keep (u : Vals) : ∀ n < ds.length, update b'.guards w.committed.length u n = b'.guards n := fun n h => update_of_ne (len ▸ h.ne) ..
  have pass (v : Party G → OutputShares) (j) : (crowdAt (w.with I v) ds.length (w.due a κ s)).E j =
      fill a.transcript.task.afterCommit j ((w.due a κ s).key j) ((w.due a κ s).raw j + v j) := by
    show fill _ j _ (_ + (w.with I _).committed[ds.length]?.elim 0 _) = _
    rw [len, World.with, List.getElem?_concat_length, Transcript.after_t]; rfl
  have ct (v : Party G → OutputShares) : (crowdAt (w.with I v) ds.length (w.due a κ s)).t = a.transcript.task.afterCommit := Transcript.after_t _
  show avg (PMF.map _ _) _ ≤ avg (PMF.map _ _) _
  rw [Up.mean_map, Up.mean_map]
  by_cases hb : ∃ S key K, a.transcript.task = .batch S key K
  swap
  · have e : Aim.unguarded World.ideal w a κ = w.ideal a κ := (congrArg (PMF.map · _) (funext fun o => by
      rcases ht : a.transcript.task with _ | _ | _
      exacts [rfl, absurd ⟨_, _, _, ht⟩ hb, rfl])).trans (PMF.map_id _)
    rw [e]
    refine Up.mean_mono _ fun u _ => Up.mean_mono _ fun aim _ => Up.mean_mono _ fun π _ => ?_
    obtain ⟨T, l⟩ := tied_first hG W J same (ready aim π).well _ _ (keep (nth u)) (σ := 0) (v' := w.added a κ aim π)
      (fun j _ => by rw [pass, ct, Pi.zero_apply, sub_zero]) (fun _ => rfl)
      fun S key K ht => absurd (let ⟨S', K', h, _⟩ := Task.batch_of_after (ct _ ▸ ht); ⟨S', key, K', h⟩) hb
    exact rel _ _ _ _ _ _ T l
  obtain ⟨S, key, K, ht⟩ := hb
  obtain ⟨K', hb, -⟩ := Task.after_batch ht
  have okay : a.transcript.task.Ok := (List.forall₂_iff_get.1 (ready 0 0).well.owes).2 ds.length (by simp) (by simp [World.with, len]) |>.2.ok |>
    fun h => by simpa [due_t] using h
  obtain ⟨h, hh⟩ := leads_exists hG okay
  refine Up.mean_le _ fun u₁ _ => ?_
  refine (ideal_guards ht hh _).trans_le ((Up.mean_comm ..).trans_le (Up.mean_mono _ fun u _ => Up.mean_mono _ fun o ho => ?_))
  have bare := bare_unguarded World.ideal w a κ (by rw [ht]) o ho
  obtain ⟨c, low⟩ := lowered_first hG W torn same ht ready bare (nth u)
  refine (Up.mean_unif_add c fun π => Φ (w.added a κ (update o .macKeys (cut a.transcript.task.macCount (nth u))) π) _).symm.trans_le
    (Up.mean_mono _ fun π _ => ?_)
  obtain ⟨T, l⟩ := tied_first hG W J same (ready _ (π + c)).well _ _ (keep (nth u)) (v' := w.added a κ o π)
    (σ := fun j => w.added a κ (update o .macKeys (cut a.transcript.task.macCount (nth u))) (π + c) j - w.added a κ o π j) (fun j _ => by
      have k := (low π).off j .key nofun nofun nofun
      have := fill_sub a.transcript.task.afterCommit j ((w.due a κ s).key j) 0 ((w.due a κ s).raw j)
        (w.added a κ (update o .macKeys (cut a.transcript.task.macCount (nth u))) (π + c) j) (w.added a κ o π j)
      rw [sub_zero] at this
      rw [pass, ct, this, hb]
      refine congrArg _ (update_eq_self_iff.2 ?_)
      exact (map_zero (cutL _)).trans k.symm)
    (fun n => absurd (by rw [ct, hb]) n) fun S' key' K'' e => by
      obtain ⟨-, rfl, -⟩ := Task.batch.inj (hb.symm.trans ((ct _).symm.trans e))
      rw [len, update_self]; exact len ▸ low π
  exact rel _ _ _ _ _ _ T l
end MoulinHelped.Adaptive.Gap
