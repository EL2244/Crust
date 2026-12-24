import Refine.Nunatak.Proof.WholeLink.Swap
import Refine.Nunatak.Proof.Whole.Stays
/-! # What the engine keeps of its runs and names, under any hook -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey RState RandState Seed RAsk Bad Hook engine)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Sim LinkAsk Holder holder away leaves_bind leaves_true leaves_map leaves_mono)
open nunatak (Abort)

/-- No two requests have one name, or a slip came. -/
def One (z : Z) : Prop := Bad z ∨ ∀ x ∈ z.names, ∀ y ∈ z.names, x.2 = y.2 → x.1 = y.1
def Like (r r' : ERun) : Prop :=
  r'.me = r.me ∧ r'.plan = r.plan ∧ r'.own = r.own ∧ (r.other.isSome → r'.other = r.other ∧ r'.sid = r.sid)
structure Grows (z z' : Z) : Prop where
  runs : ∀ i : ℕ, ∀ r ∈ z.runs[i]?, ∃ r' ∈ z'.runs[i]?, Like r r'
  names : z.names ⊆ z'.names
  one : One z → One z'
def Same (z z' : Z) : Prop := Grows z z' ∧ z'.runs.length = z.runs.length
variable {z z' z'' : Z}
theorem Like.refl (r : ERun) : Like r r := ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem Grows.trans (a : Grows z z') (b : Grows z' z'') : Grows z z'' := by
  refine ⟨fun i r e => ?_, fun _ h => b.names (a.names h), b.one ∘ a.one⟩
  obtain ⟨r', e', x⟩ := a.runs i r e
  obtain ⟨r'', e'', y⟩ := b.runs i r' e'
  refine ⟨r'', e'', y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, fun o => ?_⟩
  have u := x.2.2.2 o
  have v := y.2.2.2 (u.1 ▸ o)
  exact ⟨v.1.trans u.1, v.2.trans u.2⟩
theorem Same.trans (a : Same z z') (b : Same z' z'') : Same z z'' := ⟨a.1.trans b.1, b.2.trans a.2⟩
theorem same_of (r : z'.runs = z.runs) (n : z'.names = z.names) (b : Bad z → Bad z') : Same z z' :=
  ⟨⟨fun _ x e => ⟨x, r ▸ e, .refl x⟩, n ▸ List.Subset.refl _, Or.imp b (n ▸ id)⟩, by rw [r]⟩
theorem Same.refl (z : Z) : Same z z := same_of rfl rfl id
theorem Same.then (a : Same z z') (r : z''.runs = z'.runs) (n : z''.names = z'.names) (b : z''.slips = z'.slips) : Same z z'' :=
  a.trans (same_of r n fun x => by unfold Bad at x ⊢; rwa [b])
theorem Same.slip (a : Same z z') (k P) : Same z (z'.slip k P) := by
  obtain ⟨l, e⟩ := slip_fields z' k P
  exact a.trans (same_of (by rw [e]) (by rw [e]) (bad_slip' · _ _))
theorem Same.named (a : Same z z') (rq sd) : Same z (z'.named rq sd) ∧ (rq, sd) ∈ (z'.named rq sd).names := by
  obtain ⟨l, l', e, b, o⟩ := named_fields z' rq sd
  rw [e]
  refine ⟨a.trans ⟨⟨fun _ x e => ⟨x, e, .refl x⟩, List.subset_append_left _ _, fun w => ?_⟩, rfl⟩, by simp⟩
  by_cases n : l' = []
  swap; · exact .inl n
  refine .inr fun x hx y hy s => ?_
  have f := w.resolve_left fun c => b c n
  rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
  · exact f x hx y hy s
  · obtain rfl := List.mem_singleton.1 hy; exact o n x hx s
  · obtain rfl := List.mem_singleton.1 hx; exact (o n y hy s.symm).symm
  · rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
theorem Same.set (a : Same z z') {i r} (e : z'.runs[i]? = some r) {r'} (l : Like r r') : Same z (z'.setRun i r') := by
  refine a.trans ⟨⟨fun j x h => ?_, List.Subset.refl _, id⟩, by simp [RState.setRun]⟩
  by_cases d : i = j
  · subst d
    obtain rfl := Option.some.inj (e.symm.trans h)
    exact ⟨r', by simp [RState.setRun, (List.getElem?_eq_some_iff.1 e).1], l⟩
  · exact ⟨x, by simpa [RState.setRun, List.getElem?_set_ne d] using h, .refl x⟩
theorem Same.fail (a : Same z z') {i r} (e : z'.runs[i]? = some r) : Same z (z'.failRun i r) := by
  have := a.set e (r' := { r with st := { r.st with failed := true } }) (.refl r)
  unfold RState.failRun; dsimp only; split
  exacts [this, this.then rfl rfl rfl]
variable {Q σ : Type} {R : Q → Type} (H : Hook gfField etaMac world Q R σ)
theorem seeds_same (c rq sd s) : Leaves (fun r => Same z r.2.1 ∧ r.2.1.runs = z.runs ∧ r.2.1.names = z.names)
    (H.seedsZ c rq sd z s) := leaves_bind (leaves_true _) fun x _ => by
  obtain ⟨l, e⟩ := slip_fields (z.known c rq sd x.1) .key
    ((∃ k ∈ (z.known c rq sd x.1).forgerKeys, k ∈ H.hiddenKeys x.2) ∨ ¬ (H.hiddenKeys x.2).Nodup)
  refine ⟨((Same.refl z).then (z'' := z.known c rq sd x.1) rfl rfl rfl).slip _ _, ?_, ?_⟩ <;> simp only [RState.keyCheck, e] <;> rfl
theorem runs_slip (z : Z) (k P) : (z.slip k P).runs = z.runs := by obtain ⟨l, e⟩ := slip_fields z k P; rw [e]
theorem take_same {i r} (e : z.runs[i]? = some r) (A c piece b s) : Leaves (fun x => Same z x.2.1) (z.takeBody H A c piece i r b s) := by
  unfold RState.takeBody
  split
  swap; · exact .refl z
  split
  swap; · exact .refl z
  refine leaves_bind (seeds_same H ..) fun x a => leaves_bind (leaves_true _) fun y _ => ?_
  have k {P₁ P₂ P₃ : Prop} {st d} : Same z ((((x.2.1.slip .coin P₁).slip .dealerRel P₂).slip .signerRel P₃).setRun i
      { r with st := st, done := d }) :=
    (((a.1.slip _ _).slip _ _).slip _ _).set (by rw [runs_slip, runs_slip, runs_slip, a.2.1]; exact e) (.refl r)
  dsimp only
  split
  · show Same z _; split; exacts [k, k.then rfl rfl rfl]
  · split
    · split
      · exact leaves_bind (leaves_true _) fun _ _ => k.then rfl rfl rfl
      · exact k.then rfl rfl rfl
    · exact k
theorem part_same (A c piece i x mac s) : Leaves (fun r => Same z r.2.1) (engine H A c piece (.inr (.part i x mac)) (z, s)) := by
  cases x
  all_goals
    simp only [engine]
    split; swap; · exact .refl z
    rename_i r e
    split; swap; · exact .refl z
    split; swap; · exact .refl z
    refine leaves_bind (seeds_same H ..) fun x a => leaves_bind (leaves_true _) fun y _ => ?_
    have k {P : Prop} {st gs} : Same z ((x.2.1.slip .part P).setRun i { r with st := st, gs := gs }) :=
      (a.1.slip _ _).set (by rw [runs_slip, a.2.1]; exact e) (.refl r)
    split
    · refine leaves_bind (leaves_true _) fun _ _ => ?_
      split
      exacts [leaves_bind (leaves_true _) fun _ _ => k, k]
    · exact k
theorem answer_same {L : ℕ} (C : Nunatak.Engine.Wire.Code gfField etaMac L) (hash pad i y) (v : Z × σ) :
    Leaves (fun r => r.2.1 = v.1) (Nunatak.Engine.Wire.answer C H hash pad i y v) := by
  unfold Nunatak.Engine.Wire.answer
  split
  · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
  · rfl
/-- The asks that add no run. -/
def Level : Asking → Prop
  | .inr (.pass (.start _) _) | .inr (.pass (.join ..) _) => False
  | _ => True
variable {g : (z : Call gfField etaMac) → z.Reply} (ho : ∀ z s, Leaves (·.1 = g z) (H.ora (.inr z) s))
include ho in
theorem adopt_same (A c piece i n₂ s) : Leaves (fun x => Same z x.2.1 ∧ (x.1.isSome → ∀ r ∈ z.runs[i]?, ∃ r' ∈ x.2.1.runs[i]?,
      r'.request = some ⟨r.plan, r.own, n₂⟩ ∧ r'.sid = some (g (.sid ⟨r.plan, r.own, n₂⟩)) ∧
      (⟨r.plan, r.own, n₂⟩, g (.sid ⟨r.plan, r.own, n₂⟩)) ∈ x.2.1.names))
    (engine H A c piece (.inr (.adopt i n₂)) (z, s)) := by
  simp only [engine]
  split; swap; · exact ⟨.refl z, nofun⟩
  rename_i r e
  split; swap; · exact ⟨.refl z, nofun⟩
  rename_i w
  refine leaves_bind (ho _ _) fun y hy => leaves_bind (seeds_same H ..) fun x a => ?_
  have n := (Same.refl z).named ⟨r.plan, r.own, n₂⟩ y.1
  have e' : x.2.1.runs[i]? = some r := by
    obtain ⟨_, _, q, -⟩ := named_fields z ⟨r.plan, r.own, n₂⟩ y.1
    rw [a.2.1, q]; exact e
  refine ⟨(n.1.trans a.1).set e' ⟨rfl, rfl, rfl, by simp [w.2]⟩, fun _ r₀ e₀ => ?_⟩
  obtain rfl := Option.some.inj (e.symm.trans e₀)
  refine ⟨{ r with other := some n₂, sid := some y.1 }, by simp [RState.setRun, (List.getElem?_eq_some_iff.1 e').1], ?_, congrArg some hy, ?_⟩
  · simp [Nunatak.Engine.Run.request, w.1]
  · show _ ∈ x.2.1.names; rw [a.2.2, ← hy]; exact n.2
theorem Same.push (a : Same z z') (r : ERun) : Grows z { z' with runs := z'.runs ++ [r] } ∧
    ({ z' with runs := z'.runs ++ [r] } : Z).runs.length = z.runs.length + 1 ∧
    ({ z' with runs := z'.runs ++ [r] } : Z).runs[z.runs.length]? = some r :=
  ⟨a.1.trans ⟨fun i x e => ⟨x, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, .refl x⟩,
    List.Subset.refl _, id⟩, by simp [a.2], by simp [← a.2]⟩
theorem start_grows (A c piece m s) : Leaves (fun x => match x.1 with
      | none => Same z x.2.1
      | some n => Grows z x.2.1 ∧ x.2.1.runs.length = z.runs.length + 1 ∧
          ∃ r ∈ x.2.1.runs[z.runs.length]?, r.me = 0 ∧ r.plan = m ∧ r.own = n)
    (engine H A c piece (.inr (.start m)) (z, s)) := by
  simp only [engine]
  split; swap; · exact Same.refl z
  refine leaves_bind (leaves_true _) fun n _ => ?_
  have a := (((Same.refl z).slip .fresh (∃ r ∈ z.runs, r.own = n)).then (z'' := RState.reads _ m) rfl rfl rfl).push
    ⟨m.roles 1, 0, m, n, none, none, RState.gOf (RState.reads (z.slip .fresh (∃ r ∈ z.runs, r.own = n)) m) (m.roles 1) m,
      ⟨none, [], [], false⟩, false, none⟩
  exact ⟨a.1, a.2.1, _, a.2.2, rfl, rfl, rfl⟩
include ho in
theorem join_grows (A c piece m n₁ s) : Leaves (fun x => match x.1 with
      | none => Same z x.2.1
      | some n => Grows z x.2.1 ∧ x.2.1.runs.length = z.runs.length + 1 ∧ (⟨m, n₁, n.1⟩, g (.sid ⟨m, n₁, n.1⟩)) ∈ x.2.1.names ∧
          ∃ r ∈ x.2.1.runs[z.runs.length]?, r.request = some ⟨m, n₁, n.1⟩ ∧ r.sid = some (g (.sid ⟨m, n₁, n.1⟩)))
    (engine H A c piece (.inr (.join m n₁)) (z, s)) := by
  simp only [engine]
  split; swap; · exact Same.refl z
  refine leaves_bind (leaves_true _) fun n _ => leaves_bind (ho _ _) fun y hy => leaves_bind (seeds_same H ..) fun x a => ?_
  have k := ((Same.refl z).slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨m, n₁, n⟩ y.1
  have b := (k.1.trans a.1).push ⟨m.roles 2, 1, m, n, some n₁, some y.1, x.2.1.gOf (m.roles 2) m, ⟨none, [], [], false⟩, false, none⟩
  exact ⟨b.1, b.2.1, by show _ ∈ x.2.1.names; rw [a.2.2, ← hy]; exact k.2, _, b.2.2, rfl, congrArg some hy⟩
theorem host_same {L : ℕ} (C : Nunatak.Engine.Wire.Code gfField etaMac L) (hash pad A c piece x) (l : Level x) (s f) :
    Leaves (fun r => Same z r.2.1.1) (Nunatak.Engine.Wire.host C H hash pad A c piece x ((z, s), f)) := by
  have two {f' : Prop} {p : Prog Q R (Option (Option (Nunatak.Engine.Body gfField) × Bool) × Z × σ)} (i)
      (a : Leaves (fun r => Same z r.2.1) p) : Leaves (fun r => Same z r.2.1.1)
        (p >>= fun y => (fun r => (r.1, (r.2, f'))) <$> Nunatak.Engine.Wire.answer C H hash pad i y.1 y.2) :=
    leaves_bind a fun y hy => leaves_map (leaves_mono (answer_same H C hash pad i _ _) fun _ e => e ▸ hy)
  rcases x with y | y | ⟨x, hx⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · refine leaves_map (leaves_bind (leaves_true _) fun r _ => Same.slip ?_ _ _)
    split
    exacts [((Same.refl z).named _ _).1, (Same.refl z).then rfl rfl rfl, (Same.refl z).then rfl rfl rfl, .refl z]
  · refine leaves_bind (leaves_true _) fun _ _ => ?_
    cases y
    exacts [.refl z, ((Same.refl z).then (z'' := { z with forgerKeys := z.forgerKeys ++ [_] }) rfl rfl rfl).slip _ _]
  · refine leaves_map ?_
    cases x with
    | start | join => exact l.elim
    | part | body | relay | spoil | view => cases hx
    | sign x => cases x <;> first | exact Same.refl z | exact leaves_map (leaves_mono (leaves_true _) fun _ _ => .refl z)
    | adopt i n₂ =>
      simp only [engine]
      split; swap; · exact .refl z
      rename_i r e
      split; swap; · exact .refl z
      rename_i w
      refine leaves_bind (leaves_true _) fun y _ => leaves_bind (seeds_same H ..) fun x a => ?_
      obtain ⟨_, _, q, -⟩ := named_fields z ⟨r.plan, r.own, n₂⟩ y.1
      exact (((Same.refl z).named _ _).1.trans a.1).set (r := r) (by rw [a.2.1, q]; exact e) ⟨rfl, rfl, rfl, by simp [w.2]⟩
    | deal rq =>
      simp only [engine]
      split; swap; · exact .refl z
      refine leaves_bind (leaves_true _) fun y _ => leaves_bind (seeds_same H ..) fun x a => ?_
      have k := ((Same.refl z).named rq y.1).1.trans a.1
      split
      exacts [leaves_bind (leaves_true _) fun _ _ => k.then rfl rfl rfl, k]
    | onlineKey =>
      simp only [engine]
      split; swap; · exact .refl z
      split; swap; · exact .refl z
      exact leaves_bind (seeds_same H ..) fun x a => a.1
  · exact two i (part_same H ..)
  · simp only [Nunatak.Engine.Wire.host]
    split; swap; · exact .refl z
    rename_i r v e _
    split; swap; · exact .refl z
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun o _ => ?_
    cases o
    exacts [(Same.refl z).fail e, two i (take_same H e ..)]

end Refine.Nunatak.Whole
