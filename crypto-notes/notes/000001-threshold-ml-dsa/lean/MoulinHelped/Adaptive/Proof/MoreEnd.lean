import MoulinHelped.Adaptive.Proof.MorePatch
import MoulinHelped.Adaptive.Proof.MoreOut
import MoulinHelped.Adaptive.Proof.MoreBent
import MoulinHelped.Adaptive.Proof.MoreSide
import MoulinHelped.Adaptive.Proof.PatchRound
/-! # The right draws, from the last state of the left run -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {no k : ℕ} {f : Coins G → Coins G} {a b : PrepRun G} {c : ℕ → Coins G} {Y : ℕ → OutputShares}

theorem redoRun_fixed (fed : redo w ω = w) (ha : a ∈ w.runs) : redoRun w ω a = a := by
  have r : w.runs.map (redoRun w ω) = w.runs := congrArg World.runs fed
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem ha
  have := congrArg (·[i]?) r
  simpa [lt] using this
theorem put_fixed (fed : redo w ω = w) (k : ℕ) : w.put k ((ω k).T, (ω k).dith) = w := by
  let _ := Bad.of (∅ : Finset (Party G))
  have t : w.tables.zipIdx.map (fun y => (y.1.1, (ω (w.tables.length - 1 - y.2)).T)) = w.tables := congrArg World.tables fed
  have t' : (w.put k ((ω k).T, (ω k).dith)).tables = w.tables := by
    refine List.ext_getElem (by simp [World.put]) fun i h h' => ?_
    have := congrArg (·[i]?) t
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem h', Option.map_some, zero_add, Option.some.injEq] at this
    simp only [World.put, List.getElem_map, List.getElem_zipIdx, zero_add]
    split_ifs with e
    · rw [← this, show w.tables.length - 1 - i = k by omega]
    · rfl
  have r' : (w.put k ((ω k).T, (ω k).dith)).runs = w.runs := by
    rw [put_runs]
    refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
    have := redoRun_fixed fed ha
    unfold World.putRun
    split_ifs with e
    · rw [redoRun, if_pos ⟨e.1, e.2.2⟩, e.2.1] at this; exact this
    · rfl
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
theorem own_redone [Bad] (nd : (w.tables.map (·.1)).Nodup) (i : w.index b.transcript = some k) : (redo w c).own (redoRun w c b) =
    ⟨fun x => (b.own.1.named x).getD (if x ∈ G.corrupt then 0 else ((c k).T b.party x, (c k).T x b.party)), b.own.1.received,
      if b.party ∈ b.transcript.task.rounders ∧ 2 ≤ b.transcript.past.length ∧ b.transcript.task.attempts ≠ 0 then nth ((c k).dith b.party) else b.own.2⟩ := by
  have e := redo_lookup (ω := c) nd i
  unfold redoRun
  split_ifs <;> simp only [World.own, e, i, Option.getD_some, Option.elim]
section
variable (patches : Patch.Patches) (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (inv : Inv g P j Sx ω zf nf lf)
include inv in
theorem cold_fed : redo (cold P zf) ω = cold P zf := by
  rw [← frozen_redo inv.sane.toTidy inv.fed.redo (fun _ _ _ _ => rfl), inv.fed.redo]
include inv in
theorem later_zero {I y} (hI : zf.w.committed[no]? = some I) (hy : nf.moved[no]? = some y)
    (hid : Hidden (mat g I.1.1) (loose Sx I.1.1 no) (tot no - y.total)) : Hidden (mat g I.1.1) (fun _ => 0) (tot no - y.first) := by
  have := later_hidden (Y := fun _ => tot no - y.total) inv hI hy hid
  rwa [sub_add_sub_cancel'] at this
include fit bears inv in
/-- The change of pads is short, lies on the holders outside P and sums to 0. -/
theorem Made.even (made : Made P j ω tot zf nf) {I y κ} (hI : zf.w.committed[no]? = some I) (hy : nf.moved[no]? = some y)
    (ha : zf.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome) = some a) (hκ : a.result = some κ)
    (pt : Patched j a.transcript.task) (hid : Hidden (mat g I.1.1) (fun _ => 0) (tot no - y.first)) :
    ∑ i ∈ a.transcript.task.holders \ P, tot.dep no i = 0 ∧ (∀ i, cut (2 ^ 21, 2 ^ 21) (tot.dep no i) = tot.dep no i) ∧
      ∀ i ∉ a.transcript.task.holders \ P, tot.dep no i = 0 := by
  have mem := List.mem_of_find?_eq_some ha
  have sid : a.transcript.sid = some I.1 := by have := List.find?_some ha; simp only [decide_eq_true_eq] at this; exact this.1
  have task := sid_first sid
  have sub : zf.fallen ⊆ P := inv.sub
  have bP : G.Bears P := bears.mono (subset_insert _ _)
  let _ := Bad.of P
  have tidy := inv.sane.toTidy
  have hw : (cold P zf).TidyF Task.plan := World.TidyF.frozen sub inv.sane.tidy
  have mem' : zf.w.freeze zf.fallen P a ∈ (cold P zf).runs := frozen_runs ▸ List.mem_map_of_mem mem
  obtain ⟨c₀, -, fa⟩ := Fallen.fine_of_mem hw mem'
  have ok : a.transcript.task.Ok := fa.task.1
  have ok' := ok.after (fit.ok bP)
  have dep := made.dep no I hI y hy
  rw [task] at dep
  refine ⟨?_, fun i => ?_, fun i hi => (dep i).trans (if_neg fun q => hi q.2)⟩
  · rw [sum_congr rfl fun i hi => (dep i).trans (if_pos ⟨pt, hi⟩)]
    cases found zf.s no with
    | none => exact sum_const_zero
    | some p =>
      have index : zf.w.index a.transcript = some y.k := by rw [World.index, sid]; exact (inv.fed.moved no I hI y hy).1
      have snd := tidy.sound fit sub mem bP (inv.clean a mem (by rw [hκ]; rfl))
      obtain ⟨v, hv⟩ := World.TidyF.outs_curve (a := zf.w.freeze zf.fallen P a) (fit.ok bP) fit.fitting hw mem' hκ pt.2 snd
      rw [corrupt_of] at hv
      rw [← Task.after_old]
      refine deposit_sum fit bears ok' ((Task.after_new _).trans pt.2) (Task.after_k _) hid (fun k => v k .macKeys) (y.first .macKeys) fun i hi => ?_
      rw [Task.after_old] at hi
      have e := holds_scene fit bP tidy sub tidy sub (World.Grows.refl _) mem hκ index (a := a) rfl ω (κ' := κ) (h' := i)
        (sdiff_subset_sdiff (Task.holders_subset _) subset_rfl hi)
      have hv := hv i hi
      rw [cold_fed inv] at e
      change κ.out i ((cold P zf).holds a.transcript i) = curve a.transcript.task.f v (G.point i) at hv
      rw [e] at hv
      rw [Pi.single_eq_same, made.mac no I hI y hy a ha κ hκ, task, Task.after_f, Task.after_home, Pi.add_apply, Pi.smul_apply]
      refine congrArg (· + _) ((congrFun hv _).trans ?_)
      simp [curve, Finset.sum_apply]
  · rw [dep]
    split_ifs
    · cases found zf.s no with
      | none => exact (cutL _).map_zero
      | some p => exact deposit_short fit ok'
    · exact (cutL _).map_zero
include patches fit out bears inv
/-- What the patch of a session gives. -/
theorem Case.facts (made : Made P j ω tot zf nf)
    (later : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, ∀ y ∈ nf.moved[no]?, Hidden (mat g I.1.1) (fun _ => 0) (tot no - y.first)) (wide : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, ∀ y ∈ nf.moved[no]?, Within I.1.1 (Told zf.w no) (tot no))
    (h : Case P j tot zf nf no k f) : ∃ I ∈ zf.w.committed[no]?, ∃ y ∈ nf.moved[no]?, ∃ a ∈ zf.w.runs, ∃ κ h,
    (a.transcript.sid = some I.1 ∧ zf.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome) = some a) ∧ a.result = some κ ∧
    Patched j a.transcript.task ∧ k = y.k ∧ zf.w.index a.transcript = some k ∧
    let X := Later.scene Task.plan (cold P zf) a κ h
    Patch.Due P j X ∧ Bijective f ∧ @Scene.Sound (Bad.of P) G X ((ω k).T, (ω k).dith) ∧ ∀ u, coinLaw G (f u) = coinLaw G u ∧ Patch.Bent P X u (f u) ∧
      (@Scene.Sound (Bad.of P) G X (u.T, u.dith) → f u = ω k → Kept P j X { y with total := tot no } (tot.dep no) (tot.mac no) u (f u)) := by
  obtain ⟨I, hI, y, hy, a, ha, κ, hκ, pt, rfl, rfl⟩ := h
  have mem := List.mem_of_find?_eq_some ha
  have sid : a.transcript.sid = some I.1 := by have := List.find?_some ha; simp only [decide_eq_true_eq] at this; exact this.1
  have sub : zf.fallen ⊆ P := inv.sub
  have bP : G.Bears P := bears.mono (subset_insert _ _)
  let _ := Bad.of P
  have hw : (cold P zf).TidyF Task.plan := World.TidyF.frozen sub inv.sane.tidy
  have mem' : zf.w.freeze zf.fallen P a ∈ (cold P zf).runs := frozen_runs ▸ List.mem_map_of_mem mem
  obtain ⟨c₀, -, fa⟩ := Fallen.fine_of_mem hw mem'
  have ok : a.transcript.task.Ok := fa.task.1
  obtain ⟨h, lead⟩ := leads_exists (fit.ok bP) ok
  have due := inv.sane.toTidy.due fit sub mem hκ out bears pt.1 pt.2 lead
  obtain ⟨idx, -, -, -⟩ := inv.fed.moved no I hI y hy
  have within := wide no I hI y hy
  have index : zf.w.index a.transcript = some y.k := by rw [World.index, sid]; exact idx
  have task : I.1.1 = a.transcript.task := by obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 sid; rw [← e]
  have told : Told zf.w no = fun τ => (κ.revealed τ).isSome = true := by
    funext τ
    refine propext ⟨?_, fun t => ⟨I, hI, a, mem, sid, κ, hκ, t⟩⟩
    rintro ⟨I', hI', b, hb, sb, κ', hκ', t⟩
    cases hI.symm.trans hI'
    have := @World.TidyF.same_pass G (Bad.of zf.fallen) _ _ _ _ _ (inv.sane.toTidy.ok fit) inv.sane.tidy mem hκ hb _ hκ' (sb.trans sid.symm)
    exact this.1 ▸ t
  rw [task, told] at within
  have reach : Patch.Reach (Later.scene Task.plan (cold P zf) a κ h) (tot no) := Within.reach within
  have works : Patch.Solves P j (Later.scene Task.plan (cold P zf) a κ h).crew a.transcript κ (tot no) (Patch.delta a.transcript (tot no)) ∧
      ∃ kind : ∀ {G : Setup}, Task G → Prop, Patch.Works kind ∧ kind a.transcript.task := by
    by_cases h0 : a.transcript.task.slots = 0
    · refine ⟨?_, _, patches.2.2.2.1, h0⟩
      by_cases h1 : a.transcript.task.attempts = 0
      · refine patches.1 G P j _ _ due ?_ reach
        have old := pt.2
        show a.transcript.task matches .keygen _
        generalize a.transcript.task = t at ok h1 old
        rcases t with _ | ⟨S, key, K, k', w', T3⟩ | ⟨S, key, ρ⟩
        · rfl
        · have := ok.2.2.2.1; simp only [Task.attempts] at h1; omega
        · exact absurd old (nonempty_iff_ne_empty.1 ok.2.2.2.2.2)
      · exact patches.2.1 G P j _ _ due ⟨h1, h0⟩ reach
    · exact ⟨patches.2.2.1 G P j _ _ due h0 reach, _, patches.2.2.2.2, h0⟩
  obtain ⟨solves, kind, works, hk⟩ := works
  obtain ⟨bij, rest⟩ := works G P j _ { y with total := tot no } due hk solves
  obtain ⟨sum, short, away⟩ := made.even fit bears inv hI hy ha hκ pt (later no I hI y hy)
  refine ⟨I, hI, y, hy, a, mem, κ, h, ⟨sid, ha⟩, hκ, pt, rfl, index, due, padded_bij.comp bij, ?_, fun u =>
    ⟨law_padded.trans (rest u).1, bent_pads due (rest u).2.1, fun snd e => kept_pads due ((rest u).2.2 snd) sum short away
      (sub_eq_zero.1 ((later no I hI y hy).other .macKeys nofun nofun)) fun i _ => ?_⟩⟩
  swap
  · exact (made.mac no I hI y hy a ha κ hκ i).trans (by rw [← e, task]; rfl)
  have snd := inv.sane.toTidy.sound fit sub mem bP (inv.clean a mem (by rw [hκ]; rfl))
  refine (hw.scene_sound (a := zf.w.freeze zf.fallen P a) (k := y.k) (fit.ok bP) mem' hκ index).1 ?_
  rw [put_fixed (cold_fed inv)]
  exact snd
end

/-- Each message is what the right draws give. -/
theorem seen_redo (fit : G.Fit) (bears : G.Bears (insert j P)) (inv : Inv g P j Sx ω zf nf lf)
    (rows : ∀ k a b, a ∈ P ∨ b ∈ P → (ω' k).T a b = (ω k).T a b) (dith : ∀ k, ∀ i ∈ P, (ω' k).dith i = (ω k).dith i)
    (kept : ∀ k, ω' k ≠ ω k → ∃ a ∈ zf.w.runs, ∃ κ h y dep mac, a.result = some κ ∧ a.transcript.task.receivers = ∅ ∧ zf.w.index a.transcript = some k ∧
      Kept P j (Later.scene Task.plan (cold P zf) a κ h) y dep mac (ω' k) (ω k)) : @World.Seen (Bad.of P) G (redo (cold P zf) ω') := by
  let _ := Bad.of P
  have sub : zf.fallen ⊆ P := inv.sub
  have hG : G.Ok := fit.ok (bears.mono (subset_insert _ _))
  have hw : (cold P zf).TidyF Task.plan := World.TidyF.frozen sub inv.sane.tidy
  have seen : (cold P zf).Seen := World.Seen.frozen sub inv.sane.seen
  have fed := cold_fed inv
  intro b' hb' y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (redo_runs ▸ hb')
  have hy' : y ∈ b.log := by rwa [redoRun_eq] at hy
  obtain ⟨c₀, -, fb⟩ := Fallen.fine_of_mem hw hb
  have left : (cold P zf).own b = (redo (cold P zf) ω).own (redoRun (cold P zf) ω b) := by rw [redoRun_fixed fed hb, fed]
  rw [seen b hb y hy', left]
  by_cases hp : b.transcript.past = []
  · have sid : b.transcript.sid = none := by simp [Transcript.sid, hp]
    have e (c : ℕ → Coins G) : redoRun (cold P zf) c b = b := if_neg fun t => by simp [hp] at t
    simp only [e, World.own, sid, Option.bind_none]
  obtain ⟨k, ib⟩ := Option.isSome_iff_exists.1 (fb.mate hp).2
  rw [own_redone hw.tables ib, own_redone hw.tables ib]
  by_cases same : ω' k = ω k
  · rw [same]
  by_cases inP : b.party ∈ P
  · simp only [rows k b.party _ (.inl inP), rows k _ b.party (.inr inP), dith k _ inP]
  obtain ⟨a, ha, κ, h, y₀, dep, mac, hκ, old, ia, K⟩ := kept k same
  have mem' : zf.w.freeze zf.fallen P a ∈ (cold P zf).runs := frozen_runs ▸ List.mem_map_of_mem ha
  have sid : b.transcript.sid = a.transcript.sid := by
    have ia' : (cold P zf).index a.transcript = some k := ia
    unfold World.index at ib ia'
    obtain ⟨I, e, q⟩ := Option.bind_eq_some_iff.1 ib
    obtain ⟨I', e', q'⟩ := Option.bind_eq_some_iff.1 ia'
    obtain ⟨_, q, -⟩ := List.idxOf?_eq_some_iff.1 q
    obtain ⟨_, q', -⟩ := List.idxOf?_eq_some_iff.1 q'
    rw [e, e', ← q, q']
  have mate : (cold P zf).peerRun a.transcript b.party = some b := by rw [← Later.mate_congr sid]; exact (fb.mate hp).1
  have task : b.transcript.task = a.transcript.task := mate_task mate
  have party : b.party ∈ a.transcript.task.parties \ P := by
    have := fb.task.2
    rw [task, old, union_empty] at this
    exact mem_sdiff.2 ⟨this, inP⟩
  obtain ⟨b₁, m⟩ := hw.locked (a := zf.w.freeze zf.fallen P a) hG mem' hκ (Later.honest_old (by rw [corrupt_of]; exact party))
  obtain rfl : b₁ = b := Option.some.inj (m.mate.symm.trans mate)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy')
  have sent : ((a.transcript.task.plan.party a.transcript.task b₁.party).sent a.transcript.gots)[i]? = some y.1 := by
    have := congrArg (·[i]?) (Fallen.mate_sent m hw)
    simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_take] at this
    split_ifs at this
    exact this.symm
  have holds (u : Coins G) : Patch.holds P (Later.scene Task.plan (cold P zf) a κ h).crew a.transcript u.T u.dith b₁.party =
      ⟨fun x => (b₁.own.1.named x).getD (if x ∈ G.corrupt then 0 else (u.T b₁.party x, u.T x b₁.party)), b₁.own.1.received,
        if b₁.party ∈ b₁.transcript.task.rounders ∧ 2 ≤ b₁.transcript.past.length ∧ b₁.transcript.task.attempts ≠ 0 then nth (u.dith b₁.party)
        else b₁.own.2⟩ := by
    simp only [Patch.holds, SessionView.holds, Scene.crew, Later.scene_own mate, m.two, true_and, task]
    congr 1
    split_ifs with e
    · rfl
    · exact (fb.early.2.2.1 fun t => e (task ▸ t.2)).symm
  have := K.speech b₁.party party (i + 1)
  simp only [Patch.speech, Nat.add_sub_cancel] at this
  erw [sent] at this
  rw [← holds, ← holds]
  exact this

theorem finish (patches : Patch.Patches) (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (last : zf.fallen = P) (inv : Inv g P j Sx ω zf nf lf)
    (made : Made P j ω tot zf nf) (sum : ∀ no : ℕ, ∀ y ∈ nf.moved[no]?, tot no = y.total + Y no)
    (hY : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, Hidden (mat g I.1.1) (loose Sx I.1.1 no) (Y no) ∧ Within I.1.1 (Told zf.w no) (Y no)) :
    ∃ ω', Pact g P j Sx ω ω' tot zf nf ∧ (∀ k, nf.coins.length ≤ k → ω' k = ω k) ∧ (∀ k, coinLaw G (ω' k) = coinLaw G (ω k)) ∧
      (∀ k, (ω' k).round = (ω k).round) ∧ ∀ z' n', Near P j ω' tot zf nf z' n' → n'.extra = Y →
        patch P j (z', n') = ({ zf with links := z'.links }, { n' with coins := nf.coins }) := by
  have wide (no : ℕ) (I) (hI : I ∈ zf.w.committed[no]?) (y) (hy : y ∈ nf.moved[no]?) : Within I.1.1 (Told zf.w no) (tot no) :=
    sum no y hy ▸ (inv.fed.moved no I hI y hy).2.2.2.add (hY no I hI).2
  have total (no : ℕ) (I) (hI : I ∈ zf.w.committed[no]?) (y) (hy : y ∈ nf.moved[no]?) : Hidden (mat g I.1.1) (loose Sx I.1.1 no) (tot no - y.total) := by
    rw [sum no y hy, add_sub_cancel_left]; exact (hY no I hI).1
  have later (no : ℕ) (I) (hI : I ∈ zf.w.committed[no]?) (y) (hy : y ∈ nf.moved[no]?) := later_zero inv hI hy (total no I hI y hy)
  have has (no : ℕ) (I) (hI : I ∈ zf.w.committed[no]?) : ∃ y, nf.moved[no]? = some y :=
    ⟨_, List.getElem?_eq_getElem (inv.fed.length ▸ (List.getElem?_eq_some_iff.1 hI).1)⟩
  have run (no : ℕ) (I) (hI : I ∈ zf.w.committed[no]?) : ∃ a κ, zf.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome) = some a ∧
      a.result = some κ ∧ I.1.1 = a.transcript.task := by
    obtain ⟨b, hb, sb, kb⟩ := ((@World.TidyF.passed G (Bad.of zf.fallen) _ _ inv.sane.tidy).2 I.1).1 (List.mem_map_of_mem (List.mem_of_getElem? hI))
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨b, hb, decide_eq_true ⟨sb, kb⟩⟩ :
      (zf.w.runs.find? fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome).isSome)
    have sa := List.find?_some ha
    simp only [decide_eq_true_eq] at sa
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 sa.2
    exact ⟨a, κ, ha, hκ, sid_first sa.1⟩
  let ω' (k : ℕ) : Coins G := if h : ∃ p : ℕ × (Coins G → Coins G), Case P j tot zf nf p.1 k p.2 then surjInv
    (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, bij, -⟩ := h.choose_spec.facts patches fit out bears inv made later wide; exact bij.2 :
      Surjective h.choose.2) (ω k) else ω k
  have back (no k f) (c : Case P j tot zf nf no k f) : f (ω' k) = ω k := by
    have h : ∃ p : ℕ × (Coins G → Coins G), Case P j tot zf nf p.1 k p.2 := ⟨(no, f), c⟩
    obtain ⟨_, rfl⟩ := h.choose_spec.unique inv.sane.toTidy inv.fed c
    simp only [ω', dif_pos h]
    exact surjInv_eq _ _
  have rest (k) (c : ¬ ∃ no f, Case P j tot zf nf no k f) : ω' k = ω k := dif_neg fun ⟨p, h⟩ => c ⟨_, _, h⟩
  have facts (no k f) (c : Case P j tot zf nf no k f) : ∃ I ∈ zf.w.committed[no]?, ∃ y ∈ nf.moved[no]?, ∃ a ∈ zf.w.runs, ∃ κ h,
      (a.transcript.sid = some I.1 ∧ zf.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome) = some a) ∧ a.result = some κ ∧
      Patched j a.transcript.task ∧ k = y.k ∧ zf.w.index a.transcript = some k ∧
      let X := Later.scene Task.plan (cold P zf) a κ h
      Patch.Due P j X ∧ Kept P j X { y with total := tot no } (tot.dep no) (tot.mac no) (ω' k) (ω k) ∧ Patch.Bent P X (ω' k) (ω k) ∧ @Scene.Sound (Bad.of P) G X ((ω' k).T, (ω' k).dith) ∧
        @Scene.Sound (Bad.of P) G X ((ω k).T, (ω k).dith) ∧ coinLaw G (ω' k) = coinLaw G (ω k) := by
    obtain ⟨I, hI, y, hy, a, ha, κ, h, sid, hκ, pt, e, index, due, -, snd, all⟩ := c.facts patches fit out bears inv made later wide
    obtain ⟨law, bent, kept⟩ := all (ω' k)
    rw [back no k f c] at law bent kept
    have snd' := sound_bent due bent snd
    exact ⟨I, hI, y, hy, a, ha, κ, h, sid, hκ, pt, e, index, due, kept snd' rfl, bent, snd', snd, law.symm⟩
  have split (k) (p : Prop) (h₀ : ω' k = ω k → p) (h₁ : ∀ no f, Case P j tot zf nf no k f → p) : p := by
    by_cases c : ∃ no f, Case P j tot zf nf no k f
    · obtain ⟨no, f, c⟩ := c; exact h₁ no f c
    · exact h₀ (rest k c)
  have rows (k a b) (h : a ∈ P ∨ b ∈ P) : (ω' k).T a b = (ω k).T a b := split k _ (fun e => by rw [e]) fun no f c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, K, -⟩ := facts no k f c
    exact (K.rows a b (h.imp (fun m t => (mem_sdiff.1 t).2 m) fun m t => (mem_sdiff.1 t).2 m)).symm
  have own (k i) (hi : i ∈ P) : (ω' k).dith i = (ω k).dith i ∧ (ω' k).wide i = (ω k).wide i :=
    split k _ (fun e => by rw [e]; exact ⟨rfl, rfl⟩) fun no f c => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, due, K, -⟩ := facts no k f c
      refine ⟨funext fun x => ?_, ?_⟩
      · rw [K.dith i x, (Patch.source_cases due i).resolve_right fun t => (mem_sdiff.1 t.1).2 hi, ite_self]
      · obtain ⟨h, hh⟩ := due.lead
        have := (mem_sdiff.1 (mem_of_min hh)).2
        rw [K.wide h hh]
        split_ifs
        · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne (fun e : i = j => out (e ▸ hi)) fun e : i = h => this (e ▸ mem_insert_of_mem hi)]
        · rfl
  have pact : Pact g P j Sx ω ω' tot zf nf := by
    refine ⟨rows, own, fun k => split k _ (fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩) fun no f c => ?_,
      seen_redo fit bears inv rows (fun k i hi => (own k i hi).1) fun k ne => split k _ (fun e => absurd e ne) fun no f c => ?_,
      fun k ne => split k _ (fun e => absurd (congrArg shorn e) ne) fun no f c => ?_, total, fun no I hI y hy pt => ?_,
      fun no I hI c => funext fun i => ?_, fun no I hI y hy ready i hi p o A keys => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, K, -⟩ := facts no k f c
      exact ⟨K.same.1.symm, K.same.2.1.symm, K.same.2.2.symm⟩
    · obtain ⟨_, _, y, -, a, ha, κ, h, -, hκ, pt, -, index, -, K, -⟩ := facts no k f c
      exact ⟨a, ha, κ, h, _, _, _, hκ, pt.2, index, K⟩
    · obtain ⟨_, _, y, -, a, ha, κ, h, -, hκ, pt, -, index, -⟩ := facts no k f c
      exact ⟨a, ha, index, by rw [hκ]; rfl, pt⟩
    · obtain ⟨a, κ, ha, hκ, task⟩ := run no I hI
      obtain ⟨I', hI', y', hy', a', ha', κ', h, sid, hκ', -, -, -, due, K, bent, s1, s2, -⟩ :=
        facts no y.k _ ⟨I, hI, y, hy, a, ha, κ, hκ, task ▸ pt, rfl, rfl⟩
      cases hI.symm.trans hI'; cases hy.symm.trans hy'
      exact ⟨a', ha', κ', h, sid.1, hκ', due, K, bent, s1, s2⟩
    · obtain ⟨y, hy⟩ := has no I hI
      rw [made.dep no I hI y hy]
      split_ifs with q
      · cases found zf.s no with
        | none => rfl
        | some p => exact sub_eq_zero.2 (deposit_none ((later no I hI y hy).smul _)
            ((@Task.after_tries (Bad.of P) G _).trans (c.resolve_left (not_not.2 q.1)))).symm
      · rfl
    · have hid := (later no I hI y hy).smul (zeroOn P I.1.1.committee i - zeroOn (insert j P) I.1.1.committee i)
      rw [deposit_pad, made.dep no I hI y hy]
      by_cases pt : Patched j I.1.1
      · obtain ⟨q, hq⟩ := found_of ready
        obtain ⟨b, hb, rfl, res⟩ := found_some hq
        obtain ⟨I', hI', et, -⟩ := (inv.live b hb).home
        cases hI.symm.trans hI'
        have A' := ((inv.live b hb).ready q res).1
        rw [et, mat_after] at A'
        rw [if_pos ⟨pt, hi⟩, hq, Option.elim, Patch.deposit, deposit_cut, @Task.after_home (Bad.of P),
          ← deposit_diff hid (A.trans A'.symm) ((keys pt).trans (by rw [Pi.single_eq_same])), add_sub_cancel]
      · rw [if_neg fun q => pt q.1, ← cutL_apply, map_zero, add_zero]
        by_cases home : G.committee j = I.1.1.committee
        · refine deposit_none hid ((@Task.after_tries (Bad.of P) G _).trans ?_)
          have new : I.1.1.receivers ≠ ∅ := fun old => pt ⟨home, old⟩
          generalize I.1.1 = t at new
          cases t <;> first | rfl | exact absurd rfl new
        · rw [zeroOn_far home, sub_self, zero_smul, add_zero]
  have met : Met P j ω' tot zf nf := by
    refine ⟨fun no I hI y hy a ha κ hκ pt i hi => ?_, fun no I hI pt i => ?_⟩
    · have task : I.1.1 = a.transcript.task := by
        obtain ⟨_, _, ha', -, task⟩ := run no I hI
        cases ha.symm.trans ha'; exact task
      obtain ⟨I', hI', y', hy', a', -, κ', h, sid, hκ', -, -, -, -, K, -⟩ := facts no y.k _ ⟨I, hI, y, hy, a, ha, κ, hκ, task ▸ pt, rfl, rfl⟩
      cases hI.symm.trans hI'; cases hy.symm.trans hy'; cases ha.symm.trans sid.2; cases hκ.symm.trans hκ'
      rw [task] at hi ⊢
      exact K.mac i hi
    · obtain ⟨y, hy⟩ := has no I hI
      obtain ⟨a, κ, ha, hκ, task⟩ := run no I hI
      obtain ⟨I', hI', y', hy', a', -, κ', h, sid, -, -, -, -, due, -⟩ := facts no y.k _ ⟨I, hI, y, hy, a, ha, κ, hκ, task ▸ pt, rfl, rfl⟩
      cases hI.symm.trans hI'; cases ha.symm.trans sid.2
      obtain ⟨x, hx⟩ := due.lead
      obtain ⟨even, short, away⟩ := made.even fit bears inv hI hy ha hκ (task ▸ pt) (later no I hI y hy)
      rw [task]
      exact pad_pads hx even short away i
  refine ⟨ω', pact, fun k le => split k _ id fun no f c => ?_, fun k => split k _ (fun e => by rw [e]) fun no f c => ?_,
    fun k => split k _ (fun e => by rw [e]) fun no f c => ?_,
    fun z' n' near extra => patch_eq fit out bears last inv pact back rest made met sum (fun no I hI => (hY no I hI).1) near extra⟩
  · obtain ⟨I, hI, y, hy, -, -, -, -, -, -, -, rfl, -⟩ := facts no k f c
    obtain ⟨lt, -⟩ := List.idxOf?_eq_some_iff.1 (inv.fed.moved no I hI y hy).1
    rw [inv.fed.coins] at le
    simp only [List.length_map, List.length_range, List.length_reverse] at le lt
    omega
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := facts no k f c
    exact law
  · have e := back no k f c
    obtain ⟨_, -, _, -, _, -, _, -, -, -, rfl⟩ := c
    rw [← e]
    exact (Patch.coins_round ..).symm
end MoulinHelped.Adaptive.More
