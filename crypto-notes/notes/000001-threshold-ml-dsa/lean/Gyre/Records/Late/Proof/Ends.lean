import Gyre.Records.Late.Proof.Translate
import Gyre.Records.Late.Proof.Blank
import Gyre.Reshare.Proof.Said
import Gyre.Reshare.Proof.Agree
import Gyre.Reshare.Proof.Points
import Gyre.Reshare.Proof.Givers
import Gyre.Engine.Proof.Formed
/-! # Without luck honest givers agree, and a forgery in the late game is one in the game of `Gyre.Reshare` -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (nodup_eraseDups card_ext)
open Gyre.Reshare (Basic skeleton passing Passed pointsOf rowsOf clear badCoin tapeClear)
variable {p : Setup} {κ : Kinds p}

theorem sid'_of_proc {ν} {ρ : Record κ} (hI : Inv ν ρ) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ ρ.procs) {sid M}
    (hb : x.batch = some (sid, M)) : sid' ρ sid = (task' ρ x.job, members ρ sid) := by
  obtain ⟨o, l, -⟩ := hI.joined x hx sid M hb
  exact sid'_list hB l

/-- The name that a job names is the translation of the line of its process. -/
theorem line_of_name {ν} {ρ : Record κ} (hI : Inv ν ρ) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ ρ.procs) {a} (h : x.job.name = some a) :
    ∃ l, x.line = some l ∧ ρ.Held l ∧ nameOf ρ a = name' ρ l ∧ l.com = x.job.com := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((line_isSome hI hx).2 (by simp [h]))
  obtain ⟨h₁, n₁, c₁⟩ := held_line hI hx hl
  rw [h] at n₁; cases n₁
  exact ⟨l, hl, h₁, nameOf_eq hI hB h₁, c₁⟩

theorem eraseDups_length_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β) (l : List α)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).eraseDups.length = l.eraseDups.length := by
  have nd₁ : (l.eraseDups.map f).Nodup :=
    (nodup_eraseDups l).map_on fun a ha b hb e => inj a (List.mem_eraseDups.1 ha) b (List.mem_eraseDups.1 hb) e
  apply le_antisymm
  · rw [← List.length_map (f := f)]
    refine (List.subperm_of_subset (nodup_eraseDups _) fun y hy => ?_).length_le
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hy)
    exact List.mem_map.2 ⟨a, List.mem_eraseDups.2 ha, rfl⟩
  · rw [← List.length_map (f := f)]
    refine (List.subperm_of_subset nd₁ fun y hy => ?_).length_le
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨a, List.mem_eraseDups.1 ha, rfl⟩)

theorem view_snoc {D : Finset (Party p)} {h : Party p → Option (Header p)} {rest V : View p} {m : Bytes}
    (e : Event.dealt D h :: rest = V ++ [.message m]) : ∃ V', rest = V' ++ [.message m] := by
  cases V with
  | nil => simp at e
  | cons v V' => simp only [List.cons_append, List.cons.injEq] at e; exact ⟨V', e.2⟩

section Excuse
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank)
  (hB : Bound s.blank.log)
include hI hB

omit hν in
/-- A vouch that the game of `Gyre.Reshare` counts, read in the late game. -/
theorem vouch_of {x : Proc κ} (hx : x ∈ s.procs) {sid M} (hb : x.batch = some (sid, M)) {c : Claim κ × View p} (hc : c ∈ x.said)
    {V : View p} {m : Bytes} (e : Statement.vouch (V ++ [.message m]) = claim' s.blank c.1) :
    ∃ Vd W rest, c.1 = .vouch Vd ∧ W ∈ x.seen ∧ Chain s.log W.head c.2 Vd ∧ view s.blank W.head c.2 = V ++ [.message m] ∧
      c.2 = rest ++ [.message m] ∧ ∃ k n D g u, .datum (.first sid k n D g u) W.head ∈ s.log := by
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  obtain ⟨y, r⟩ := c
  cases y with
  | shares _ _ => simp [claim'] at e
  | vote => simp [claim'] at e
  | vouch Vd =>
    simp only [claim', Statement.vouch.injEq] at e
    obtain ⟨W, hW, -, ch⟩ := hI.said x.blank hx' (.vouch Vd) r hc
    obtain ⟨-, -, -, g, u, f, -⟩ := hI.tested x.blank hx' _ hb W hW
    have ev := viewAt_eq hB ⟨_, _, _, _, _, _, f⟩ ch
    rw [ev, view_eq hB f] at e
    obtain ⟨V', hV'⟩ := view_snoc e.symm
    exact ⟨Vd, W, V', rfl, hW, ch, by rw [view_eq hB f]; exact e.symm, hV', _, _, _, _, _, f⟩

include hν in
theorem excused_of (hp : p.N ≤ 2 ^ 20) {a : Line κ} (ha : s.blank.Held a) (s' : Reshare.State p)
    (hs : ∀ j sid y, (j, sid, y) ∈ s'.said ↔ ∃ x ∈ s.procs, x.party = j ∧ ∃ b ∈ x.batch, sid = sid' s.blank b.1 ∧
      ∃ c ∈ x.said, y = claim' s.blank c.1) {m : Bytes} (hE : s'.Excused (name' s.blank a) m) : s.Excused a m := by
  obtain ⟨name, w, B, r, M', V, hroot, hok, hfit, hc⟩ := hE
  set S : Finset (Party p) := {j | (j, ((⟨.sign name w B, r⟩ : Task p), M'), Statement.vouch (V ++ [.message m])) ∈ s'.said}
  have hS : 0 < #S := by
    have h₁ := hok.2.1
    have h₂ : #(p.C ∩ name.com.members) ≤ name.com.f := Name.Fit.com hfit
    omega
  obtain ⟨j₀, hj₀⟩ := card_pos.1 hS
  obtain ⟨x₀, hx₀, -, ⟨sid, M⟩, hb₀, hsid₀, c₀, hc₀, ey₀⟩ := (hs _ _ _).1 (mem_filter.1 hj₀).2
  have hx₀' : x₀.blank ∈ s.blank.procs := mem_blank.2 ⟨x₀, hx₀, rfl⟩
  rw [Option.mem_def] at hb₀
  have es₀ := hsid₀
  rw [sid'_of_proc hI hB hx₀' hb₀] at es₀
  have et : Reshare.Kind.sign name w B = (task' s.blank x₀.job).kind := congrArg (·.1.kind) es₀
  cases hj : x₀.job with
  | keygen c => simp [hj, task'] at et
  | reshare c a' => simp [hj, task'] at et
  | sign c a' w' B' =>
    simp only [hj, task', Reshare.Kind.sign.injEq] at et
    obtain ⟨en, rfl, rfl⟩ := et
    obtain ⟨line, hl, held, el, -⟩ := line_of_name (a := a') hI hB hx₀' (by simp [Proc.blank, hj, Job.name])
    rw [el] at en
    subst en
    rw [name'_root] at hroot
    rw [name'_com] at hok hc
    obtain ⟨Vd₀, W₀, rest₀, eC₀, hW₀, ch₀, ev₀, er₀, _, _, D₀, g₀, u₀, f₀⟩ := vouch_of hI hB hx₀ hb₀ hc₀ ey₀
    refine ⟨c, a', w, B, sid, Vd₀, line, name_inj hp hν hI hB (held_root hI held) ha hroot, (name'_fit _ _).1 hfit, hok,
      hc.trans (Nat.add_le_add_left (card_le_card fun j hjS => ?_) _)⟩
    obtain ⟨x, hx, hpx, ⟨sid₁, M₁⟩, hb, es, cc, hcc, ey⟩ := (hs _ _ _).1 (mem_filter.1 hjS).2
    have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
    rw [Option.mem_def] at hb
    obtain ⟨o₁, l₁, -⟩ := hI.joined _ hx' _ _ hb
    obtain ⟨o₀, l₀, -⟩ := hI.joined _ hx₀' _ _ hb₀
    have e1 : sid' s.blank sid₁ = sid' s.blank sid := es.symm.trans hsid₀
    obtain rfl := sid_inj hν hI hB l₁ l₀ e1
    obtain ⟨ej, -, -, -⟩ := list_unique hB l₁ l₀
    obtain ⟨Vd, W, rest, eC, hW, ch, ev, er, _, _, D, g, u, f⟩ := vouch_of hI hB hx hb hcc ey
    obtain ⟨eh, er'⟩ := view_inj hp hν hI hB f f₀ (ev.trans ev₀.symm)
    rw [eh] at ch
    obtain rfl := chain_det hI (by rw [er'] at ch; exact ch) ch₀
    refine mem_filter.2 ⟨mem_univ _, x, hx, hpx, ej.trans hj, (line_job hI hB hx' hx₀' (congrArg Job.name ej)).trans hl, by simp [hb], rest, ?_⟩
    have : cc = (.vouch Vd, rest ++ [.message m]) := by rw [← eC, ← er]
    rw [← this]; exact hcc
end Excuse

section Born
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank) (hB : Bound s.blank.log)
include hI hB

omit hν in
theorem first_list {y : Mark κ} (hy : y ∈ s.first) :
    sid' s.blank y.sid = (task' s.blank y.job, members s.blank y.sid) ∧ ∃ j M o k, .datum (.list j M o k) y.sid ∈ s.log := by
  obtain ⟨x, hx, hj, -, hb, -⟩ := hI.first y hy
  obtain ⟨M, e⟩ := batch_of hb
  obtain ⟨o, l, -⟩ := hI.joined x hx _ M e
  exact ⟨by rw [sid'_of_proc hI hB hx e, hj], _, _, _, _, l⟩

include hν in
theorem born_eq (s' : Reshare.State p) (hf : s'.first = s.first.map fun y => (sid' s.blank y.sid, viewAt s.blank y.V, y.count)) :
    s'.born.length = s.born.length := by
  unfold Reshare.State.born State.born
  rw [hf, ← List.map_reverse, List.filterMap_map]
  trans ((s.first.reverse.filterMap fun x => match x.job with | .keygen _ => some x.sid | _ => none).map (sid' s.blank)).eraseDups.length
  · congr 2
    rw [List.map_filterMap]
    refine List.filterMap_congr fun y hy => ?_
    obtain ⟨e1, -⟩ := first_list hI hB (List.mem_reverse.1 hy)
    have e2 : (sid' s.blank y.sid).1.kind = (task' s.blank y.job).kind := by rw [e1]
    simp only [Function.comp, e2]
    cases y.job <;> rfl
  refine eraseDups_length_map _ _ fun a ha b hb eab => ?_
  simp only [List.mem_filterMap, List.mem_reverse] at ha hb
  obtain ⟨y, hy, ey⟩ := ha
  obtain ⟨y', hy', ey'⟩ := hb
  obtain ⟨-, _, _, _, _, l⟩ := first_list hI hB hy
  obtain ⟨-, _, _, _, _, l'⟩ := first_list hI hB hy'
  have a1 : y.sid = a := by cases hj : y.job <;> simp [hj] at ey; exact ey
  have a2 : y'.sid = b := by cases hj : y'.job <;> simp [hj] at ey'; exact ey'
  rw [← a1, ← a2] at eab ⊢
  exact sid_inj hν hI hB l l' eab

include hν in
theorem protects_of (hp : p.N ≤ 2 ^ 20) {a : Line κ} (ha : s.blank.Held a) (fit : a.Fit) (hP : s.Protects a) (s' : Reshare.State p)
    (hf : s'.first = s.first.map fun y => (sid' s.blank y.sid, viewAt s.blank y.V, y.count)) : s'.Protects (name' s.blank a) := by
  refine ⟨(name'_fit _ _).2 fit, fun x' hx' old new hk hroot hfit => ?_⟩
  rw [hf] at hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
  obtain ⟨e1, -⟩ := first_list hI hB hy
  have e2 : (task' s.blank y.job).kind = .reshare old new := by rw [← hk, e1]
  obtain ⟨x, hx, hj, hl, -⟩ := hI.first y hy
  cases hy' : y.job with
  | keygen c => simp [hy', task'] at e2
  | sign c a' w B => simp [hy', task'] at e2
  | reshare c a' =>
    simp only [hy', task', Reshare.Kind.reshare.injEq] at e2
    obtain ⟨en, rfl⟩ := e2
    obtain ⟨line, hl', held, el, -⟩ := line_of_name (a := a') hI hB hx (by rw [hj, hy']; rfl)
    rw [el] at en
    subst en
    rw [name'_root] at hroot
    exact hP y hy c a' hy' line (hl.symm.trans hl') (name_inj hp hν hI hB (held_root hI held) ha hroot) ((name'_fit _ _).1 hfit)
end Born

section Miss
variable {ρ : Record κ}
/-- The headers that a process accepted. -/
def headsOf (ρ : Record κ) (x : Proc κ) : Party p → Option (Head κ) := epsilon fun h => ρ.heads x h
theorem miss_spec (hp : p.N ≤ 2 ^ 20) (hB : Bound ρ.log) (sid : κ.Digest) (j : Party p) : ∀ a, ∀ x ∈ ρ.member sid a, ∀ h, ρ.heads x.1 h →
    ∀ i, ∀ k ∈ h i, ∀ b ∈ x.1.batch, ∑ e, x.1.job.com.point j ^ e.val • k.sigma x.1.job.com b.2 i e ≠ miss ρ sid j := by
  apply epsilon_spec (p := fun u => ∀ a, ∀ x ∈ ρ.member sid a, ∀ h, ρ.heads x.1 h → ∀ i, ∀ k ∈ h i, ∀ b ∈ x.1.batch,
    ∑ e, x.1.job.com.point j ^ e.val • k.sigma x.1.job.com b.2 i e ≠ u)
  let val : Party p × Party p → Ext Fq := fun ai => match ρ.member sid ai.1 with
    | some x => match headsOf ρ x.1 ai.2, x.1.batch with
      | some k, some b => ∑ e, x.1.job.com.point j ^ e.val • k.sigma x.1.job.com b.2 ai.2 e
      | _, _ => 0
    | none => 0
  have hsur : ¬ Function.Surjective val := fun hs => by
    have := Fintype.card_le_of_surjective val hs
    rw [card_ext, Fintype.card_prod, Fintype.card_fin] at this
    have h1 : p.N * p.N ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul hp hp
    have h2 : 2 ^ 20 * 2 ^ 20 < q ^ 16 := by norm_num [q]
    omega
  obtain ⟨u, hu⟩ := not_forall.1 hsur
  refine ⟨u, fun a x hx h hh i k hk b hb e => hu ⟨(a, i), ?_⟩⟩
  rw [Option.mem_def] at hx hk hb
  have eh : headsOf ρ x.1 = h := heads_unique hB (epsilon_spec (p := fun h => ρ.heads x.1 h) ⟨h, hh⟩) hh
  simp only [val, hx, eh, hk, hb]
  exact e
end Miss

theorem filler_total (γ : Ext Fq) (m : Ext Fq) :
    total γ (fun t : Fin (p.rows + 16) => if p.rows ≤ t.val then nth m (t.val - p.rows) else 0) = m := by
  unfold total
  have h0 : ∑ t ∈ range p.rows, nth (fun t : Fin (p.rows + 16) => if p.rows ≤ t.val then nth m (t.val - p.rows) else 0) t •
      γ.pow (t + 1) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have ht' := mem_range.1 ht
    simp [nth, show t < p.rows + 16 by omega, show ¬ p.rows ≤ t by omega]
  rw [h0, add_zero]
  funext k
  simp [Ext.read, nth, show p.rows + k.val < p.rows + 16 by omega, k.isLt]

theorem accepted_blank {s : State κ} {sid : κ.Digest} {i j : Party p} {d : Digests κ} {w : Rows p Fq} (hi : i ∈ p.C)
    (h : s.blank.Accepted sid i d j w) : s.Accepted sid i d j w := by
  obtain ⟨x, hx, g, hh, hd, hw⟩ := h
  rw [Option.mem_def, member_blank, Option.map_eq_some_iff] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨sid', V, u, e1, e2, e3⟩ := hh
  exact ⟨x', hx', g, ⟨sid', V, u, e1, e2, e3⟩, hd, by simpa [Proc.blank, hi] using hw⟩

section Batch
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank) (hB : Bound s.blank.log)
  {y : Proc κ} (hy : y ∈ s.procs) {sid : κ.Digest} {ML : Hellos κ} (hb : y.batch = some (sid, ML))
include hI hB hy hb
/-- The batch of a process, read in the game of `Gyre.Reshare`. -/
theorem batch_task : (sid' s.blank sid).1 = task' s.blank y.job := by
  rw [sid'_of_proc hI hB (x := y.blank) (mem_blank.2 ⟨y, hy, rfl⟩) hb]; rfl
theorem batch_com : (sid' s.blank sid).1.com = y.job.com := by
  rw [batch_task hI hB hy hb]; exact task_com hI hB (x := y.blank) (mem_blank.2 ⟨y, hy, rfl⟩)
theorem batch_comOf : comOf s.blank sid = y.job.com := by
  obtain ⟨o, l, -⟩ := hI.joined y.blank (mem_blank.2 ⟨y, hy, rfl⟩) _ _ hb
  exact comOf_eq hB l
theorem batch_sigma (i : Party p) (k : Head κ) : (header' s.blank sid i k).sigma = k.sigma y.job.com ML i := by
  obtain ⟨o, l, -⟩ := hI.joined y.blank (mem_blank.2 ⟨y, hy, rfl⟩) _ _ hb
  obtain ⟨n, el⟩ := listOf_eq hB l
  simp only [header', el, Option.elim]; rfl
include hν in
theorem batch_listed (i : Party p) : ((sid' s.blank sid).2 i).isSome ↔ (ML i).isSome := by
  obtain ⟨o, l, -⟩ := hI.joined y.blank (mem_blank.2 ⟨y, hy, rfl⟩) _ _ hb
  exact (members_eq hν hI hB l i).1
include hν in
theorem batch_members (i : Party p) (h : ((sid' s.blank sid).2 i).isSome) : i ∈ y.job.com.members := by
  obtain ⟨o, l, -⟩ := hI.joined y.blank (mem_blank.2 ⟨y, hy, rfl⟩) _ _ hb
  exact (list_ok hI hB l).2.2.2 i ((batch_listed hν hI hB hy hb i).1 h)
include hν in
theorem batch_rows : rowsOf (sid' s.blank sid) = rows y.job ML := by
  have hc : #{i | ((sid' s.blank sid).2 i).isSome} = count ML := by
    unfold count; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    exact batch_listed hν hI hB hy hb i
  simp only [rowsOf, rows, hc, batch_task hI hB hy hb, task'_rows]
include hν in
theorem batch_size (D : Finset (Party p)) : Reshare.size (sid' s.blank sid) D = rows y.job ML * (#D - y.job.com.f) := by
  simp only [Reshare.size, batch_rows hν hI hB hy hb, batch_com hI hB hy hb]
/-- A program reads the key of a name alone. -/
theorem batch_program {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {S : Type} [CommRing S] [Algebra Fq S] (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) :
    program Γ H E n s1 τ (sid' s.blank sid).1.kind = program Γ H E n s1 τ (y.job.kind (y.named.getD 0).1 (y.named.getD 0).2) := by
  rw [batch_task hI hB hy hb]
  cases hj : y.job with
  | keygen c => rfl
  | reshare c a => rfl
  | sign c a w B =>
    obtain ⟨l, hl, -, el, -⟩ := line_of_name (a := a) hI hB (x := y.blank) (mem_blank.2 ⟨y, hy, rfl⟩) (by simp [Proc.blank, hj, Job.name])
    have hl : y.line = some l := hl
    simp only [task', Job.kind, program, el, name'_key, Face.named, hl, Option.map_some, Option.getD_some, Name.key]
/-- The headers behind the first transcript of a process. -/
theorem batch_heads {W} (hW : y.seen = some W) {c m g u} (hf : .datum (.first sid c m W.D g u) W.head ∈ s.log) : s.blank.heads y.blank g := by
  obtain ⟨-, -, -, g', u', f, -⟩ := hI.tested y.blank (mem_blank.2 ⟨y, hy, rfl⟩) _ hb W hW
  have := hB _ _ _ hf f; simp only [Datum.first.injEq] at this
  obtain ⟨-, -, -, -, rfl, rfl⟩ := this
  exact ⟨(sid, ML), W, u, hb, hW, f⟩
end Batch

section Deal
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hp : p.N ≤ 2 ^ 20) (hν : Function.Injective ν) (hI : Inv ν s.blank)
  (hB : Bound s.blank.log)
include hp hν hI hB

/-- A member that passes the header of a corrupt dealer in `Gyre.Reshare` accepted those points in the late game. -/
theorem passing_accepted {y : Proc κ} (hy : y ∈ s.procs) {sid ML} (hb : y.batch = some (sid, ML)) {W} (hW : y.seen = some W) {c m g u}
    (hf : .datum (.first sid c m W.D g u) W.head ∈ s.log) {i : Party p} (hi : i ∈ p.C) {k₀ : Head κ} (hk : g i = some k₀) {j : Party p}
    (hj : j ∈ passing (sid' s.blank sid) (header' s.blank sid i k₀) (pointsFor s.blank sid i k₀.digests)) :
    s.blank.Accepted sid i k₀.digests j (pointsFor s.blank sid i k₀.digests j) := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy'
  have hm := member_eq (sid := sid) hν hI hB hn rfl (by simp [Proc.blank, hb])
  simp only [passing, mem_filter, mem_univ, true_and] at hj
  obtain ⟨hjC, -, hs⟩ := hj
  by_cases ha : ∃ w, s.blank.Accepted sid i k₀.digests j w
  · obtain ⟨w, hw⟩ := ha
    rw [accepted hi hjC hw]; exact hw
  · exfalso
    have hne : j ≠ i := fun e => hjC (e ▸ hi)
    have pf : pointsFor s.blank sid i k₀.digests j =
        fun t => if p.rows ≤ t.val then nth (miss s.blank sid j) (t.val - p.rows) else 0 := by
      simp only [pointsFor, if_neg hne, dif_neg ha]
    rw [pf, filler_total, batch_sigma hI hB hy hb, batch_com hI hB hy hb] at hs
    exact miss_spec hp hB sid j y.party (y.blank, n) hm g (batch_heads hI hB hy hb hW hf) i k₀ hk (sid, ML) hb hs

theorem deal_luck {y : Proc κ} (hy : y ∈ s.procs) {sid ML} (hb : y.batch = some (sid, ML)) {W} (hW : y.seen = some W) {c m g u}
    (hf : .datum (.first sid c m W.D g u) W.head ∈ s.log) {i : Party p} (hi : i ∈ p.C) {k₀ : Head κ} (hk : g i = some k₀)
    (hnf : ¬ y.job.com.OnDegree (passing (sid' s.blank sid) (header' s.blank sid i k₀) (pointsFor s.blank sid i k₀.digests))
      (pointsFor s.blank sid i k₀.digests)) : DealLuck s := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  have ok : y.job.com.Ok := (hI.sound _ hy').1
  set A := passing (sid' s.blank sid) (header' s.blank sid i k₀) (pointsFor s.blank sid i k₀.digests)
  set v := pointsFor s.blank sid i k₀.digests
  have hA : A ⊆ y.job.com.members := fun j hj => batch_members hν hI hB hy hb j (mem_filter.1 hj).2.2.1
  obtain ⟨t, ht⟩ := not_forall.1 hnf
  have : ∃ J ⊆ A, #J = y.job.com.f + 2 ∧ ¬ ∃ P : Polynomial Fq, P.natDegree ≤ y.job.com.f ∧ ∀ j ∈ J, P.eval (y.job.com.point j) = v j t := by
    by_contra hc
    push Not at hc
    exact ht (Reshare.fits_of_subsets ok A hA (fun j => v j t) fun J hJ hc' => hc J hJ hc')
  obtain ⟨J, hJ, hc, hJf⟩ := this
  have t₀ := tested_first hI hB hy' hb hW hf i
  have hiD : i ∈ W.D := by
    by_contra hiD; rw [if_neg hiD, hk] at t₀; cases t₀
  rw [if_pos hiD] at t₀
  obtain ⟨-, k', hk', r⟩ := t₀
  rw [Option.mem_def, hk] at hk'; cases hk'
  rw [if_pos hi] at r
  obtain ⟨w, key, a, γ, u', -, -, -, r4, r5, -, r6, -⟩ := r
  refine ⟨y, hy, (sid, ML), hb, i, k₀.digests, a, γ, hi, r4, r5, J, v, hc, fun j hj => accepted_blank hi
    (passing_accepted hp hν hI hB hy hb hW hf hi hk (hJ hj)), ?_, k₀.sigma y.job.com ML i, (κ.cuts _ _ _ _).1 r6, fun j hj => ?_⟩
  · rintro ⟨P, hP⟩
    exact hJf ⟨(P t).poly, y.job.com.natDegree_of_cut (hP t).1, fun j hj => by rw [Committee.eval_poly, (hP t).2 j hj]⟩
  · have := (mem_filter.1 (hJ hj)).2.2.2
    rw [batch_sigma hI hB hy hb, batch_com hI hB hy hb] at this
    rw [this]
    congr 1
    exact gamma_eq hI (by rw [batch_comOf hI hB hy hb]; exact r4) r5
end Deal

section Coin
variable {ν : Fin p.procs → κ.Digest} {s : State κ} (hν : Function.Injective ν) (hI : Inv ν s.blank) (hB : Bound s.blank.log)
include hν hI hB

theorem node_shape {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) {y : Proc κ} (hy : y ∈ s.procs) {sid ML}
    (hb : y.batch = some (sid, ML)) {c m D g u head} (hf : .datum (.first sid c m D g u) head ∈ s.log) (rest : View p) :
    (skeleton Γ H E (sid' s.blank sid) (view s.blank head rest)).2 = (node Γ H E s y D rest).2 ∧
    (skeleton Γ H E (sid' s.blank sid) (view s.blank head rest)).1.front.1 = (node Γ H E s y D rest).1.front.1 := by
  rw [view_eq hB hf rest, Reshare.skeleton_eq G H E _ D _ (s.share y) (tape y.job.com D y.points) rest]
  simp only [node, hb, Option.elim, batch_size hν hI hB hy hb, batch_program hI hB hy hb, Plan.front_map]
  constructor <;> first | rfl | trivial

theorem members_self {y : Proc κ} {n : ℕ} (hn : s.procs[n]? = some y) {sid ML} (hb : y.batch = some (sid, ML)) :
    members s.blank sid y.party = some n := by
  have hn' : s.blank.procs[n]? = some y.blank := by rw [blank_get, hn]; rfl
  have hy' := List.mem_of_getElem? hn'
  obtain ⟨o, l, -⟩ := hI.joined _ hy' _ _ hb
  have hl := hI.listed _ hy' (sid, ML) hb
  obtain ⟨n', e, y', hy'', hh, -⟩ := (members_eq hν hI hB l y.party).2 (hI.honest n _ hn').1 y.hello hl
  rw [e, hello_inj hν hI hy'' hn' hh]

theorem engine_member {s' : Reshare.State p} (hp' : s'.procs = s.procs.map (proc' s.blank)) {y : Proc κ} {n : ℕ}
    (hn : s.procs[n]? = some y) {sid ML} (hb : y.batch = some (sid, ML)) :
    s'.member (sid' s.blank sid) y.party = some (proc' s.blank y) := by
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, List.mem_of_getElem? hn, rfl⟩
  have e := sid'_of_proc hI hB hy' hb
  simp only [Reshare.State.member, Option.filter_eq_some_iff, Option.bind_eq_some_iff, decide_eq_true_eq]
  refine ⟨⟨n, ?_, by rw [hp', List.getElem?_map, hn]; rfl⟩, rfl, ?_, ?_⟩
  · rw [e]; exact members_self hν hI hB hn hb
  · rw [e]; rfl
  · rw [e]; simp [proc', hb]

/-- A process accepted the points that it holds from a corrupt dealer. -/
theorem accepted_self {x : Proc κ} (hx : x ∈ s.procs) {sid ML} (hb : x.batch = some (sid, ML)) {W} (hW : x.seen = some W) {c m g u}
    (hf : .datum (.first sid c m W.D g u) W.head ∈ s.log) {i : Party p} (hC : i ∈ p.C) {k₀ : Head κ} (hk : g i = some k₀) :
    pointsFor s.blank sid i k₀.digests x.party = x.points i := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  have hn' : s.blank.procs[n]? = some x.blank := by rw [blank_get, hn]; rfl
  have hm := member_eq (sid := sid) hν hI hB hn' rfl (by simp [Proc.blank, hb])
  exact accepted hC (hI.honest n _ hn').1 ⟨(x.blank, n), hm, g, batch_heads hI hB hx hb hW hf, by simp [hk], by simp [Proc.blank, hC]⟩

/-- The points of member `x` in `Gyre.Reshare` are its points in the late game. -/
theorem pointsOf_eq {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s' : Reshare.State p} (hR : Rel Γ H E s.blank ω s s')
    {x : Proc κ} (hx : x ∈ s.procs) {sid ML} (hb : x.batch = some (sid, ML)) {W} (hW : x.seen = some W) {c m g u}
    (hf : .datum (.first sid c m W.D g u) W.head ∈ s.log) {i : Party p} (hi : i ∈ W.D) :
    pointsOf ω (sid' s.blank sid) (fun i => (g i).map (header' s.blank sid i)) i x.party = x.points i := by
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  have t₀ := tested_first hI hB hx' hb hW hf i
  rw [if_pos hi] at t₀
  obtain ⟨-, k₀, hk, r⟩ := t₀
  rw [Option.mem_def] at hk
  by_cases hC : i ∈ p.C
  · simp only [pointsOf, hk, Option.map_some, Option.bind_some, header', if_pos hC]
    exact accepted_self hν hI hB hx hb hW hf hC hk
  · rw [if_neg hC] at r
    obtain ⟨z, hz, hzo⟩ := r
    rw [Option.mem_def, member_blank, Option.map_eq_some_iff] at hz
    obtain ⟨z', hz', ez⟩ := hz
    obtain ⟨zn, zp, zb⟩ := member_spec (ρ := s) (Option.mem_def.2 hz')
    obtain ⟨Mz, ezb⟩ := batch_of zb
    have hmz : (sid' s.blank sid).2 i = some z'.2 := zp ▸ members_self hν hI hB zn ezb
    rw [hR.points x hx (sid, ML) hb W hW i hi hC z' (Option.mem_def.2 hz')]
    simp only [pointsOf, hk, Option.map_some, Option.bind_some, header', if_neg hC, hmz, Option.getD_some, batch_com hI hB hx hb,
      batch_rows hν hI hB hx hb]

theorem passed_of (hp : p.N ≤ 2 ^ 20) (hL : ¬ DealLuck s) {x : Proc κ} (hx : x ∈ s.procs) {sid ML}
    (hb : x.batch = some (sid, ML)) {W} (hW : x.seen = some W) {c m g u} (hf : .datum (.first sid c m W.D g u) W.head ∈ s.log) :
    Passed (sid' s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) x.party := by
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx'
  have hj : x.party ∉ p.C := (hI.honest n _ hn).1
  have ec := batch_com hI hB hx hb
  refine ⟨ec ▸ (hI.sound _ hx').1, fun i hi => ec ▸ batch_members hν hI hB hx hb i hi, fun i hi => ?_⟩
  have t₀ := tested_first hI hB hx' hb hW hf i
  rw [if_pos hi] at t₀
  obtain ⟨-, k₀, hk, r⟩ := t₀
  rw [Option.mem_def] at hk
  refine ⟨header' s.blank sid i k₀, by simp [hk], ?_⟩
  by_cases hC : i ∈ p.C
  · rw [if_pos hC] at r
    obtain ⟨w, key, a, γ, u', -, -, -, r4, r5, -, -, r7⟩ := r
    refine .inr ⟨pointsFor s.blank sid i k₀.digests, by simp [header', hC], ?_, ?_⟩
    · have hl : ML x.party = some x.hello := hI.listed _ hx' (sid, ML) hb
      refine mem_filter.2 ⟨mem_univ _, hj, (batch_listed hν hI hB hx hb _).2 (by simp [hl]), ?_⟩
      have eg : (header' s.blank sid i k₀).gamma = γ := gamma_eq hI (by rw [batch_comOf hI hB hx hb]; exact r4) r5
      have ex : x.blank.points i = x.points i := by simp [Proc.blank, hC]
      rw [accepted_self hν hI hB hx hb hW hf hC hk, batch_sigma hI hB hx hb, ec, eg, ← ex]; exact r7
    · rw [ec]
      exact by_contra fun hnf => hL (deal_luck hp hν hI hB hx hb hW hf hC hk hnf)
  · exact .inl (by simp [header', hC])

/-- A member that made a statement on a transcript of the batch has the same first transcript. -/
theorem said_head (hp : p.N ≤ 2 ^ 20) {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s' : Reshare.State p}
    (hR : Rel Γ H E s.blank ω s s') {y : Proc κ} (hy : y ∈ s.procs) {sid ML} (hb : y.batch = some (sid, ML)) {c m D g u head}
    (hf : .datum (.first sid c m D g u) head ∈ s.log) {j : Party p} {V : View p} {a : Statement p}
    (ha : a = .vouch (view s.blank head V) ∨ ∃ v, a = .shares (view s.blank head V) v) (hv : (j, sid' s.blank sid, a) ∈ s'.said) :
    ∃ (x : Proc κ) (n : ℕ), s.procs[n]? = some x ∧ x.party = j ∧ x.batch.map (·.1) = some sid ∧ ∃ Wx ∈ x.seen, Wx.head = head ∧ Wx.D = D := by
  obtain ⟨x, hx, hpx, ⟨sid₁, M₁⟩, hb₁, es, ⟨cy, cr⟩, hc', ey⟩ := (hR.said _ _ _).1 hv
  rw [Option.mem_def] at hb₁
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  obtain ⟨o₁, l₁, -⟩ := hI.joined _ hx' _ _ hb₁
  obtain ⟨o₀, l₀, -⟩ := hI.joined y.blank (mem_blank.2 ⟨y, hy, rfl⟩) _ _ hb
  obtain rfl := sid_inj hν hI hB l₁ l₀ es.symm
  have : ∃ Vd, view s.blank head V = viewAt s.blank Vd ∧ ∃ W ∈ x.seen, Chain s.log W.head cr Vd := by
    have hs := hI.said x.blank hx' cy cr hc'
    cases cy with
    | vote => rcases ha with rfl | ⟨v, rfl⟩ <;> simp [claim'] at ey
    | vouch Vd =>
      obtain ⟨W, hW, -, ch⟩ := hs
      rcases ha with rfl | ⟨v, rfl⟩ <;> simp only [claim', Statement.vouch.injEq, reduceCtorEq] at ey
      exact ⟨Vd, ey, W, hW, ch⟩
    | shares Vd bd =>
      obtain ⟨⟨W, hW, -, ch⟩, -⟩ := hs
      rcases ha with rfl | ⟨v, rfl⟩ <;> simp only [claim', Statement.shares.injEq, reduceCtorEq] at ey
      exact ⟨Vd, ey.1, W, hW, ch⟩
  obtain ⟨Vd, ev, Wx, hWx, ch⟩ := this
  obtain ⟨-, -, -, gx, ux, fx, -⟩ := hI.tested x.blank hx' _ hb₁ Wx hWx
  obtain ⟨eh, -⟩ := view_inj hp hν hI hB fx hf ((viewAt_eq hB ⟨_, _, _, _, _, _, fx⟩ ch).symm.trans ev.symm)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  rw [eh] at fx
  have := hB _ _ _ fx hf; simp only [Datum.first.injEq] at this
  exact ⟨x, n, hn, hpx, by simp [hb₁], Wx, hWx, eh, this.2.2.2.1⟩

/-- A lock in a fit committee rests on `f + 1` honest members with the same first transcript. -/
theorem quorum_of (hp : p.N ≤ 2 ^ 20) {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s' : Reshare.State p}
    (hR : Rel Γ H E s.blank ω s s') (hBa : Basic Γ H E ω s') {y : Proc κ} {n : ℕ} (hn : s.procs[n]? = some y) (fit : y.job.com.Fit) {sid ML}
    (hb : y.batch = some (sid, ML)) {W} (hW : y.seen = some W) {c m g u} (hf : .datum (.first sid c m W.D g u) W.head ∈ s.log)
    (hlock : (skeleton Γ H E (sid' s.blank sid) (view s.blank W.head W.rest)).2 = true) :
    ∃ J ⊆ y.job.com.members, #J = y.job.com.f + 1 ∧ ∀ j ∈ J, ∃ (x : Proc κ) (m : ℕ), s.procs[m]? = some x ∧ x.party = j ∧
      x.batch.map (·.1) = some sid ∧ ∃ Wx ∈ x.seen, Wx.head = W.head ∧ Wx.D = W.D := by
  have hy := List.mem_of_getElem? hn
  have hm := engine_member hν hI hB hR.procs hn hb
  have ec := batch_com hI hB hy hb
  have ok : y.job.com.Ok := (hI.sound y.blank (mem_blank.2 ⟨y, hy, rfl⟩)).1
  have hview : (proc' s.blank y).view = view s.blank W.head W.rest := by simp [proc', hW]
  obtain ⟨L, hL, hLa⟩ := Reshare.exists_lockedAt hlock
  obtain ⟨D, hd, V₁, e, rfl, -, -, he⟩ := hLa.shape
  have hL' := hL
  rw [view_eq hB hf] at hL'
  obtain ⟨U, hU⟩ := hL'
  simp only [List.cons_append, List.cons.injEq, Event.dealt.injEq] at hU
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hU
  rw [← List.cons_append, ← view_eq hB hf, ← hview] at hL
  have key : ∃ a : Party p → Statement p, (∀ i, a i = .vouch (view s.blank W.head V₁) ∨ ∃ v, a i = .shares (view s.blank W.head V₁) v) ∧
      2 * y.job.com.f + 1 ≤ #{i | s'.valid (sid' s.blank sid) (a i) i} := by
    rcases he with ⟨-, o, rfl⟩ | ⟨-, rfl, -⟩
    · obtain ⟨P, -, -, hc⟩ := hBa.shown _ _ _ _ o hm hL
      exact ⟨fun i => .shares _ (P.map ((sid' s.blank sid).1.com.at · i)), fun i => .inr ⟨_, rfl⟩, ec ▸ hc⟩
    · have hc := hBa.echoed _ _ _ _ hm hL
      rw [ec] at hc
      exact ⟨fun _ => .vouch _, fun _ => .inl rfl, ok.2.1.trans hc⟩
  obtain ⟨a, ha, hc⟩ := key
  set A : Finset (Party p) := {i | s'.valid (sid' s.blank sid) (a i) i}
  have hA : A ⊆ y.job.com.members := fun j hj => batch_members hν hI hB hy hb j (mem_filter.1 hj).2.1
  have hA' : y.job.com.f + 1 ≤ #(A \ p.C) := by
    have h₁ := card_sdiff_add_card_inter A p.C
    have h₂ : #(A ∩ p.C) ≤ #(p.C ∩ y.job.com.members) :=
      card_le_card fun j hj => mem_inter.2 ⟨(mem_inter.1 hj).2, hA (mem_inter.1 hj).1⟩
    have h₃ : #(p.C ∩ y.job.com.members) ≤ y.job.com.f := fit
    omega
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hA'
  refine ⟨J, fun j hj => hA (mem_sdiff.1 (hJ hj)).1, hJc, fun j hj => ?_⟩
  obtain ⟨hjA, hjC⟩ := mem_sdiff.1 (hJ hj)
  exact said_head hν hI hB hp hR hy hb hf (ha j) ((mem_filter.1 hjA).2.2.resolve_left hjC)

theorem coin_luck (hp : p.N ≤ 2 ^ 20) {Γ : Suite} (G : Γ.Good) {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s' : Reshare.State p}
    (hIs : Inv ν s) (hR : Rel Γ H E s.blank ω s s') (hBa : Basic Γ H E ω s') (hL : ¬ DealLuck s) {y : Proc κ} {n : ℕ}
    (hn : s.procs[n]? = some y) (fit : y.job.com.Fit) {sid ML} (hb : y.batch = some (sid, ML)) {W} (hW : y.seen = some W) {c m g u}
    (hf : .datum (.first sid c m W.D g u) W.head ∈ s.log) {V₀ : View p} {r : Ext Fq} (hpre : V₀ ++ [.coin r] <+: W.rest)
    (hr : r ∈ badCoin Γ H E ω (sid' s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) V₀)
    (hlock : (skeleton Γ H E (sid' s.blank sid) (view s.blank W.head W.rest)).2 = true) : CoinLuck Γ H E s := by
  have hy := List.mem_of_getElem? hn
  have ec := batch_com hI hB hy hb
  have ok : y.job.com.Ok := (hI.sound y.blank (mem_blank.2 ⟨y, hy, rfl⟩)).1
  obtain ⟨J, hJm, hJc, hJ⟩ := quorum_of hν hI hB hp hR hBa hn fit hb hW hf hlock
  choose xf' mf hxf' using hJ
  let xf : Party p → Proc κ := fun j => if h : j ∈ J then xf' j h else y
  let mfn : Party p → ℕ := fun j => if h : j ∈ J then mf j h else 0
  have hxf : ∀ j ∈ J, s.procs[mfn j]? = some (xf j) ∧ (xf j).party = j ∧ (xf j).batch.map (·.1) = some sid ∧
      ∃ Wx ∈ (xf j).seen, Wx.head = W.head ∧ Wx.D = W.D := fun j hj => by
    simp only [xf, mfn, dif_pos hj]; exact hxf' j hj
  have hm := engine_member hν hI hB hR.procs hn hb
  have hview : (proc' s.blank y).view = view s.blank W.head W.rest := by simp [proc', hW]
  refine ⟨y, hy, (sid, ML), hb, W, hW, ?_, fit, J, xf, hJc, fun j hj => ?_, V₀, r, hpre, ?_, ?_⟩
  · simp only [place, hW, Option.elim]
    rw [← (node_shape hν hI hB G H E hy hb hf W.rest).1]; exact hlock
  · obtain ⟨hm', hp', hb', Wx, hWx, eh, -⟩ := hxf j hj
    refine ⟨?_, by rw [Option.mem_def] at hWx; rw [hWx]; simp [eh]⟩
    rw [member_eq hν hIs hB hm' hp' hb']; rfl
  · have := hBa.fits _ _ _ (.dealt W.D (fun i => (g i).map (header' s.blank sid i)) :: V₀) (.coin r) hm (List.cons_ne_nil _ _)
      (by rw [hview, view_eq hB hf, List.cons_append]; exact List.cons_prefix_cons.2 ⟨rfl, hpre⟩)
    rw [← (node_shape hν hI hB G H E hy hb hf V₀).2, view_eq hB hf]; exact this
  · have hP : ∀ j ∈ J, Passed (sid' s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) j := fun j hj => by
      obtain ⟨hm', hp', hb', Wx, hWx, eh, eD⟩ := hxf j hj
      obtain ⟨Mx, ex⟩ := batch_of hb'
      have := passed_of hν hI hB hp hL (List.mem_of_getElem? hm') ex (Option.mem_def.1 hWx) (g := g) (u := u) (by rw [eh, eD]; exact hf)
      rwa [eD, hp'] at this
    have hτ : tapeClear ω (sid' s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) =
        fun u => ∑ j ∈ J, y.job.com.weight J j * tape y.job.com W.D (xf j).points u := by
      funext v
      obtain ⟨j₀, hj₀⟩ := card_pos.1 (by omega : 0 < #J)
      unfold tapeClear
      rw [← Committee.sum_weight_eval ok hJm (by have := (Reshare.tapePoly_at ω (hP j₀ hj₀) v).1; rw [ec] at this; omega)]
      refine sum_congr rfl fun j hj => ?_
      have e₂ := (Reshare.tapePoly_at ω (hP j hj) v).2
      rw [ec] at e₂
      rw [e₂]
      congr 1
      obtain ⟨hm', hp', hb', Wx, hWx, eh, eD⟩ := hxf j hj
      obtain ⟨Mx, ex⟩ := batch_of hb'
      unfold tape
      refine sum_congr rfl fun i hi => ?_
      have := pointsOf_eq hν hI hB hR (List.mem_of_getElem? hm') ex (Option.mem_def.1 hWx) (g := g) (u := u)
        (by rw [eh, eD]; exact hf) (by rw [eD]; exact hi)
      rw [hp'] at this; simp only [this]
    have hc : clear Γ H E ω (sid' s.blank sid) W.D (fun i => (g i).map (header' s.blank sid i)) = fun s1 =>
        program Γ H E (rows y.job ML * (#W.D - y.job.com.f)) s1 (fun u => ∑ j ∈ J, y.job.com.weight J j * tape y.job.com W.D (xf j).points u)
          (y.job.kind (y.named.getD 0).1 (y.named.getD 0).2) := by
      funext s1
      rw [clear, batch_size hν hI hB hy hb, batch_program hI hB hy hb, hτ]
    rw [badCoin_eq, hc] at hr
    exact hr
end Coin

section End
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Draws κ} {s : State κ} {s' : Reshare.State p}
/-- No luck in the late game means no luck in `Gyre.Reshare`. -/
theorem unlucky (G : Γ.Good) (hp : p.N ≤ 2 ^ 20) (hν : Function.Injective ω.2) (hI : Inv ω.2 s.blank) (hB : Bound s.blank.log) (hIs : Inv ω.2 s)
    (hR : Rel Γ H E s.blank ω.1 s s') (hre : Reshare.Reached Γ H E ω.1 s') (hL : ¬ Luck Γ H E s) : ¬ Reshare.Lucky Γ H E ω.1 s' := by
  have hBa := (Reshare.reaches p Γ G H E ω.1).2 s' hre
  have hDL : ¬ DealLuck s := fun h => hL (.inr (.inl h))
  rintro ⟨x', hx', fit, M, hM, D, h, V, hv, hcase⟩
  rw [hR.procs] at hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy
  have hy' : y.blank ∈ s.blank.procs := mem_blank.2 ⟨y, hy, rfl⟩
  have ec : (proc' s.blank y).task.com = y.job.com := task_com (x := y.blank) hI hB hy'
  rw [ec] at fit hcase
  simp only [proc', Option.mem_def, Option.map_eq_some_iff] at hM
  obtain ⟨⟨sid, ML⟩, hb, rfl⟩ := hM
  cases hW : y.seen with
  | none => simp [proc', hW] at hv
  | some W =>
    obtain ⟨-, -, -, g, u, hf, -⟩ := hI.tested _ hy' (sid, ML) hb W hW
    have hview : (proc' s.blank y).view = view s.blank W.head W.rest := by simp [proc', hW]
    rw [hview, view_eq hB hf] at hv
    simp only [List.cons.injEq, Event.dealt.injEq] at hv
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
    have hsid : ((proc' s.blank y).task, members s.blank sid) = sid' s.blank sid := by
      rw [sid'_of_proc hI hB hy' hb]; rfl
    rw [hsid, hview] at hcase
    rcases hcase with ⟨i, k', hk', v, hv', -, hnf⟩ | ⟨V₀, r, hpre, hr, hlock⟩
    · rw [Option.mem_def, Option.map_eq_some_iff] at hk'
      obtain ⟨k₀, hk₀, rfl⟩ := hk'
      by_cases hi : i ∈ p.C
      · have hv'' : pointsFor s.blank sid i k₀.digests = v := by simpa [header', hi] using hv'
        subst hv''
        exact hDL (deal_luck hp hν hI hB hy hb hW hf hi hk₀ hnf)
      · simp [header', hi] at hv'
    · exact hL (.inr (.inr (coin_luck hν hI hB hp G hIs hR hBa hDL hn fit hb hW hf hpre hr hlock)))
/-- Givers that disagree in the late game disagree in `Gyre.Reshare`. -/
theorem disagree_of (hI : Inv ω.2 s.blank) (hB : Bound s.blank.log) (hIs : Inv ω.2 s) (hR : Rel Γ H E s.blank ω.1 s s') (h : s.Disagree) :
    s'.Disagree Γ H E ω.1 := by
  obtain ⟨x, hx, c, a, sid, V, j, hj, fit, hb, h⟩ := h
  obtain ⟨M, hb⟩ := batch_of hb
  have hx' : x.blank ∈ s.blank.procs := mem_blank.2 ⟨x, hx, rfl⟩
  obtain ⟨l, -, held, el, ec⟩ := line_of_name (a := a) hI hB hx' (by simp [Proc.blank, hj, Job.name])
  have ec : l.com = x.job.com := ec
  have es : sid' s.blank sid = (⟨.reshare (name' s.blank l) (κ.next c), x.job.setting⟩, members s.blank sid) := by
    rw [sid'_of_proc hI hB hx' hb, ← el]
    show (task' s.blank x.job, _) = _
    rw [hj]; rfl
  refine ⟨name' s.blank l, κ.next c, x.job.setting, members s.blank sid, viewAt s.blank V, j,
    (name'_fit _ _).2 (held_fit hI held (ec ▸ fit)), fun ⟨P, hP⟩ => h ⟨P, fun k => ?_⟩⟩
  rw [name'_com, ec, ← es] at hP
  refine ⟨(hP k).1, fun i v hv => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hv)
  have ey : y.1 = (i, sid, V) := by simpa using List.find?_some hy
  have hy := List.mem_of_find?_eq_some hy
  obtain ⟨z, hz, z₁, -, z₂, W, -, rest, d, -, -, z₃, z₄⟩ := hIs.gifts y hy
  have g := hR.gifts y hy
  rw [ey] at z₁ z₂ z₃ g
  obtain ⟨M', hb'⟩ := batch_of z₂
  rw [g]
  exact (hP k).2 i ((hR.said _ _ _).2 ⟨z, hz, z₁, _, hb', rfl, _, z₃, by simp only [claim', body_eq hB z₄]⟩)
end End

theorem ends : Ends := by
  rintro p κ Γ G H E ω s s' hp ⟨hν, hI, hB, -⟩ hIs hR hre hL
  have un := unlucky G hp hν hI hB hIs hR hre hL
  refine ⟨fun h => un (Reshare.disagree_lucky G hre (disagree_of hI hB hIs hR h)), fun a k m hk hfit hP hex => ?_⟩
  have hkm := List.mem_of_find?_eq_some hk
  have hka : k.line.name = a := by simpa using List.find?_some hk
  have held : s.blank.Held k.line := ⟨{ k with s1 := 0 }, List.mem_map.2 ⟨k, hkm, rfl⟩, rfl⟩
  have en : nameOf s.blank a = name' s.blank k.line := hka ▸ nameOf_eq hI hB held
  simp only [en, name'_root]
  refine ⟨name'_key _ _, ⟨k.party, ?_⟩, (name'_fit _ _).2 hfit,
    protects_of hν hI hB hp (held_root hI held) (Line.root_fit hfit) hP s' hR.first,
    fun hE => hex (excused_of hν hI hB hp (held_root hI held) s' hR.said hE),
    born_eq hν hI hB s' hR.first, by rw [hR.first, List.map_map]; rfl, un⟩
  simp only [Reshare.State.stored, Option.isSome_map, hR.disk]
  exact List.find?_isSome.2 ⟨_, List.mem_map.2 ⟨k, hkm, rfl⟩, by simp⟩
end Gyre.Records.Late
