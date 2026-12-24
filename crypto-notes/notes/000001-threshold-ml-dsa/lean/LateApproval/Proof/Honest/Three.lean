import LateApproval.Proof.Gate.Three
import LateApproval.Statement.Honest
import MoulinTables.Proof.Honest.Run

/-! # Three rounds: lists sign after a late approval -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Book MoulinTables.Honest
open MoulinTables.Wire (sent done)
variable {p : Profile} {α : Type} {C C' : Finset p.Party} {Q : ℕ} {B : Book p} {H : Bytes → Out} {key : Key}

theorem fixed_fmap {X β : Type} {R : X → Type} (g : (x : X) → R x) (f : α → β) (c : Prog X R α) : fixed g (f <$> c) = (fixed g c).map f := by
  induction c with
  | ret a => exact (PMF.pure_map f a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih => exact ih _
/-- The late run is the run with no gate. -/
theorem run_prompt (A : Adversary p α) : (run C C' Q H key (door.prompt A)).map (fun r => ((r.1.1.1, r.1.2), r.2)) =
    fixed H ((around C C' Q A).serve (keeper key) {}) := by
  conv_rhs => rw [← transparent _ _ _ _ door A, Door.shut, around, serve_map, serve_map]
  exact (fixed_fmap ..).symm

/-! ## Records -/
/-- A position of the list on the coin has passed. -/
def Pass (n : Name) (B : Book p) : Prop := ∃ r ∈ B.records n, r.passed ≠ none
/-- What one call does to the records. -/
structure Notes (B : Book p) (x : Call p) (B' : Book p) : Prop where
  list : ∀ n t, B'.records n = some t → (∃ t' ∈ B.records n, t'.list = t.list) ∨ ∃ j, x = .list j t.list ∧ t.list.coin = n
  pass : ∀ n, (∀ j l, x = .list j l → l.coin ≠ n) → Pass n B → Pass n B'
theorem Notes.same {x} {B' : Book p} (e : B'.records = B.records) : Notes B x B' :=
  ⟨fun _ t h => .inl ⟨t, e ▸ h, rfl⟩, fun _ _ ⟨r, h, z⟩ => ⟨r, e ▸ h, z⟩⟩
theorem Notes.note {x n r r'} {B' : Book p} (hr : B.records n = some r) (e : B'.records = (B.note n r').records) (a : r.list = r'.list)
    (b : r.passed ≠ none → r'.passed ≠ none) : Notes B x B' := by
  refine ⟨fun m t h => .inl ?_, fun m _ ⟨t, h, z⟩ => ?_⟩
  · rw [e, note_records] at h
    split_ifs at h with w
    · exact ⟨r, w ▸ hr, Option.some.inj h ▸ a⟩
    · exact ⟨t, h, rfl⟩
  · by_cases w : m = n
    · obtain rfl : t = r := Option.some.inj (by rw [← hr, ← w]; exact h.symm)
      exact ⟨r', by rw [Option.mem_def, e, note_records, if_pos w], b z⟩
    · exact ⟨t, by rw [Option.mem_def, e, note_records, if_neg w]; exact h, z⟩
theorem act_notes (k : Public) (x : Call p) (B : Book p) : Leaves (fun r => Notes B x r.2) (B.act C C' Q k x) := by
  cases x with
  | list j l =>
    refine leaves_ite (fun _ => leaves_ite (fun _ => Ends.fmap _ fun κ => ⟨fun m t h => ?_, fun m no ⟨t, h, z⟩ => ⟨t, ?_, z⟩⟩) fun _ => .same rfl)
      fun _ => .same rfl
    · replace h := (note_records ..).symm.trans h
      split_ifs at h with w
      · obtain rfl := Option.some.inj h; exact .inr ⟨j, rfl, w.symm⟩
      · exact .inl ⟨t, h, rfl⟩
    · exact (note_records ..).trans ((if_neg (no j l rfl).symm).trans h)
  | step j n toss reply more =>
    simp only [Book.act]
    cases ho : B.lists j n with
    | none => exact Notes.same rfl
    | some o =>
      refine leaves_ite (fun _ => Ends.seq _ fun picks => leaves_ite (fun _ => .same rfl) fun _ => ?_) fun _ => .same rfl
      show Leaves _ ((B.records n).elim _ _)
      cases hr : B.records n with
      | none => exact Notes.same rfl
      | some r => exact leaves_ite (fun _ => Ends.seq _ fun D => Notes.note hr rfl rfl id) fun _ => .same rfl
  | ask n =>
    simp only [Book.act]
    cases hr : B.records n with
    | none => exact Notes.same rfl
    | some r =>
      simp only [Option.elim_some]
      split
      · exact leaves_ite (fun e => Ends.fmap _ fun _ => Notes.note hr rfl rfl fun z => (z e.2).elim) fun _ => .same rfl
      · exact Notes.same rfl
  | _ =>
    simp only [Book.act]
    repeat' first
      | exact Notes.same rfl
      | refine Ends.fmap _ fun _ => ?_
      | split
      | change Notes _ _ _
theorem step_notes (x : Call p) (B : Book p) : Leaves (fun r => Notes B x r.2) (Book.step C C' Q x B) := by
  unfold Book.step
  split
  · exact act_notes _ x B
  · split
    · exact leaves_ite (fun _ => .same rfl) fun _ => Ends.fmap _ fun _ => .same rfl
    · exact Notes.same rfl
theorem ask_pass (n : Name) (B : Book p) : Leaves (fun r => ∀ z, r.1 = some (some z) → Pass n r.2) (Book.step C C' Q (.ask n) B) := by
  unfold Book.step
  split
  · simp only [Book.act]
    cases hr : B.records n with
    | none => exact nofun
    | some r =>
      simp only [Option.elim_some]
      split
      · refine leaves_ite (fun _ => Ends.fmap _ fun y z e => ⟨_, (note_records ..).trans (if_pos rfl), ?_⟩) fun _ => nofun
        rw [Option.some.inj e]; nofun
      · exact nofun
  · exact nofun

/-! ## The calls of the coordinator -/
/-- The call is no List but on `l`, and no later request but on its coin. -/
def On (l : Listing p) (x : Bytes ⊕ Call p) : Prop := (∀ j l', x = .inr (.list j l') → l' = l) ∧ ∀ j n t r m, x = .inr (.step j n t r m) → n = l.coin
/-- The call is no List and no later request. -/
def Off (x : Bytes ⊕ Call p) : Prop := ∀ l, On l x
theorem only_mono {X : Type} {R : X → Type} {T T' : X → Prop} {c : Prog X R α} (h : Only T c) (i : ∀ x, T x → T' x) : Only T' c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b e => ih b (h b e)
  | ask x k ih => exact ⟨i x h.1, fun r => ih r (h.2 r)⟩
theorem asks_off (n : Name) (m i : ℕ) : Only Off (asks (p := p) n m i) := by
  induction m generalizing i with
  | zero => trivial
  | succ m ih => exact only_bind (only_call fun _ => ⟨nofun, nofun⟩) fun _ => by split; exacts [trivial, ih _]
theorem rounds_on (l : Listing p) (S : List p.Party) (κ : Toss) (plan D i) : Only (On l) (rounds S l.coin κ plan D i) := by
  induction plan generalizing D i with
  | nil => trivial
  | cons more plan ih =>
    exact only_bind (only_mapM (fun j => show Only (On l) (ask (.step j l.coin κ D more)) from only_call ⟨nofun, by rintro _ _ _ _ _ ⟨⟩; rfl⟩) _) fun _ =>
      only_bind (only_mono (asks_off ..) fun _ e => e l) fun _ => by split; exacts [trivial, ih _ _]
theorem finish_off (k : Public) (sums : List Sums) (l : Listing p) (toss r) : Only Off (finish C k sums l toss r) := by
  have hs (x) : Only Off (hashed (p := p) x) := only_call fun _ => ⟨nofun, nofun⟩
  rcases r with _ | ⟨i, z, m⟩
  · trivial
  simp only [finish, challengeOf, digest, accepts, verify, recompute]
  repeat' first
    | exact only_pure _
    | exact hs _
    | exact only_call fun _ => ⟨nofun, nofun⟩
    | refine only_each fun _ => ?_
    | refine only_bind ?_ fun _ => ?_
    | refine only_forM (fun _ => ?_) _
    | split
theorem lists_on (l : Listing p) (S : List p.Party) : Only (fun x => On l x ∧ ∀ j n t r m, x ≠ .inr (.step j n t r m)) (S.mapM fun j => ask (.list j l)) :=
  only_mapM (fun j => show Only _ (ask (.list j l)) from only_call ⟨⟨by rintro _ _ ⟨⟩; rfl, nofun⟩, nofun⟩) _
theorem serve_on (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) : Only (On l) (serveList C k sums l plan) := by
  rw [serveList_eq]
  exact only_bind (only_mono (lists_on ..) fun _ e => e.1) fun _ => only_bind (rounds_on ..) fun _ => only_mono (finish_off ..) fun _ e => e l
theorem stock_off (v : Choices p) (k : Public) : Only Off (stock C v k) := by
  simp only [stock]
  repeat' first
    | exact only_pure _
    | exact only_call fun _ => ⟨nofun, nofun⟩
    | refine only_bind ?_ fun _ => ?_
    | refine only_forM (fun _ => ?_) _
    | refine only_mapM (fun _ => ?_) _
theorem coordinate_lists (v : Choices p) (msg msg' : Bytes) :
    Only (fun x => ∀ j l, x = .inr (.list j l) → l.msg = if l.coin = 0 then msg else msg') (coordinate C v msg msg') := by
  have off {β : Type} {c : Adversary p β} (h : Only Off c) : Only (fun x => ∀ j l, x = .inr (.list j l) → l.msg = if l.coin = 0 then msg else msg') c :=
    only_mono h fun x e j l z => by
      have a := (e ⟨∅, [], 0, []⟩).1 j l z; have b := (e ⟨∅, [], 1, []⟩).1 j l z
      rw [a] at b; cases b
  rw [coordinate]
  refine only_bind (off (only_call fun _ => ⟨nofun, nofun⟩)) fun k => ?_
  split
  · refine only_bind (off (stock_off ..)) fun sums => only_bind (only_mono (serve_on ..) fun x e j l z => by rw [e.1 j l z]; rfl) fun r => ?_
    split
    · exact only_bind (only_mono (serve_on ..) fun x e j l z => by rw [e.1 j l z]; rfl) fun _ => trivial
    · trivial
  · trivial

/-! ## A list with a result has passed -/
section
variable {G : Guide p} {g : Draws p} {s : Book p × Vault p}
theorem all_step {x : Call p} {P : x.Reply → Book p → Prop} (h : Leaves (fun r => P r.1 r.2) (Book.step C C' Q x s.1)) :
    All H key C C' Q G g (ask x) s fun a t => P a t.1 := fun r hr => by
  rw [MoulinTables.ask, lawWith_call] at hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves h _ z hz
theorem all_only {T : Bytes ⊕ Call p → Prop} {I : Book p → Prop} (keep : ∀ x B, T (.inr x) → I B → Leaves (fun r => I r.2) (Book.step C C' Q x B))
    {m : Adversary p α} (hm : Only T m) (i : I s.1) : All H key C C' Q G g m s fun _ t => I t.1 := by
  induction m generalizing s with
  | ret a => exact .pure i
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hm b hb) i r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih _ (hm.2 _) ?_ r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    rcases x with x | x
    · exact lawWith_leaves (P := fun r => I r.2) (Ends.fmap _ fun _ => i) _ y hy
    · exact lawWith_leaves (keep x _ hm.1 i) _ y hy
theorem all_any (m : Adversary p α) : All H key C C' Q G g m s fun _ _ => True := fun _ _ => trivial
theorem pass_stays {n : Name} {l : Listing p} (ne : l.coin ≠ n) {m : Adversary p α} (hm : Only (On l) m) (i : Pass n s.1) :
    All H key C C' Q G g m s fun _ t => Pass n t.1 :=
  all_only (fun x B e i => Ends.mono (step_notes x B) fun _ h => h.pass n (fun j l' z => e.1 j l' (congrArg _ z) ▸ ne) i) hm i
theorem asks_pass (n : Name) (k i : ℕ) : All H key C C' Q G g (asks n k i) s fun o t => o ≠ none → Pass n t.1 := by
  induction k generalizing i s with
  | zero => exact .pure fun e => (e rfl).elim
  | succ k ih =>
    refine (all_step (P := fun a B => ∀ z, a = some (some z) → Pass n B) (ask_pass n _)).bind fun a t h => ?_
    split
    · exact .pure fun _ => h _ rfl
    · exact ih _
theorem rounds_pass (S : List p.Party) (n : Name) (κ : Toss) (plan D i) : All H key C C' Q G g (rounds S n κ plan D i) s fun o t => o ≠ none → Pass n t.1 := by
  induction plan generalizing D i s with
  | nil => exact .pure fun e => (e rfl).elim
  | cons more plan ih =>
    refine (all_any _).bind fun _ _ _ => (asks_pass _ _ _).bind fun o t h => ?_
    split
    · exact .pure fun _ => h nofun
    · exact ih _ _
theorem serve_pass (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) :
    All H key C C' Q G g (serveList C k sums l plan) s fun o t => o ≠ none → Pass l.coin t.1 := by
  rw [serveList_eq]
  refine (all_any _).bind fun _ _ _ => (rounds_pass _ _ _ _ _ _).bind fun o t h => ?_
  cases o with
  | none => exact .pure fun e => (e rfl).elim
  | some x => exact (pass_stays (l := ⟨∅, [], l.coin + 1, []⟩) (Nat.succ_ne_self _) (only_mono (finish_off ..) fun _ e => e _) (h nofun)).mono fun _ _ e _ => e
theorem coordinate_released (v : Choices p) (msg msg' : Bytes) : All H key C C' Q G g (coordinate C v msg msg') ({}, {}) fun o t =>
    (o.first ≠ none → Released t.1 msg) ∧ (o.second ≠ none → Released t.1 msg') := by
  have named := all_only (H := H) (key := key) (C := C) (C' := C') (Q := Q) (G := G) (g := g) (s := ({}, {}))
    (I := fun B => ∀ n r, B.records n = some r → r.list.msg = if n = 0 then msg else msg') (fun x B e i => Ends.mono (step_notes x B) fun _ h n t z =>
      (h.list n t z).elim (fun ⟨t', a, b⟩ => b ▸ i n t' a) fun ⟨j, a, b⟩ => b ▸ e j _ (congrArg _ a)) (coordinate_lists (C := C) v msg msg') nofun
  refine (named.and (P' := fun o t => (o.first ≠ none → Pass 0 t.1) ∧ (o.second ≠ none → Pass 1 t.1)) ?_).mono fun o t ⟨a, b, c⟩ =>
    ⟨fun e => let ⟨r, x, y⟩ := b e; ⟨0, r, x, a 0 r x, y⟩, fun e => let ⟨r, x, y⟩ := c e; ⟨1, r, x, a 1 r x, y⟩⟩
  rw [coordinate]
  refine (all_any _).bind fun k _ _ => ?_
  split
  · refine (all_any _).bind fun sums _ _ => (serve_pass _ _ _ _).bind fun r t h => ?_
    split
    · exact ((pass_stays (n := 0) (by exact one_ne_zero) (serve_on ..) (h nofun)).and (serve_pass _ _ _ _)).bind fun _ _ e => .pure ⟨fun _ => e.1, e.2⟩
    · exact .pure ⟨fun e => (e rfl).elim, fun e => (e rfl).elim⟩
  · exact .pure ⟨fun e => (e rfl).elim, fun e => (e rfl).elim⟩
end

end LateApproval.Three
