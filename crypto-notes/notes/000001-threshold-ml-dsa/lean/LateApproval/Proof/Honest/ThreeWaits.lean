import LateApproval.Proof.Honest.Silent
import LateApproval.Proof.Gate.Three
import LateApproval.Statement.Honest
import MoulinTables.Proof.Honest.Run

/-! # Three rounds: with no approval the list waits -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Honest
variable {p : Profile} {α : Type} {C C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {key : Key} {Γ : Guide p} {g : Draws p}
  {G : Gate p} {B : Book p} {s : Book p × Vault p}

theorem mem_run {A : Late p α} {r} (hr : r ∈ (run C C' Q H key A).support) :
    ∃ Γ, (r.1.1, r.1.2, r.2) ∈ (lawWith (host H key C C' Q Γ (Vault.answer key)) (door.gated A) ({}, {})).support := by
  rw [run, fixed_serve, Honest.around_eq, mem_guided] at hr
  obtain ⟨Γ, -, hr⟩ := hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact ⟨Γ, hz⟩
theorem all_leaves {m : Adversary p α} {P : α × Book p → Prop} (h : Leaves P (m.serve (parties C C' Q) s.1)) :
    All H key C C' Q Γ g m s fun a t => P (a, t.1) := fun r hr => by
  refine lawWith_leaves (h := steered H key Γ g) h s.2 ((r.1, r.2.1), r.2.2) ?_
  rw [lawWith_serve, PMF.mem_support_map_iff]
  exact ⟨r, hr, rfl⟩

/-- What holds while nobody approves. -/
structure Mute (C C' : Finset p.Party) (G : Gate p) (B : Book p) : Prop where
  (held : Held G B) (none : G.given = ∅) (sound : B.Sound C C') (ready : Three.Ready C B)
namespace Mute
variable (h : Mute C C' G B)
include h
theorem shut {j v} (e : v ∈ B.called j) : ¬ Opening v := fun o => by simpa [h.none] using h.held.given j v e o
theorem unready {n r} (e : B.records n = some r) : r.ready = 0 := by_contra fun x =>
  let ⟨_, _, f, ⟨j, hj⟩, a⟩ := h.ready n r e (Nat.pos_of_ne_zero x); h.shut (a j hj) f.opening
theorem unexcused (ok : p.Ok) (hC : #C ≤ p.f) (ν m) : ¬ Excused C B G m ν := by
  cases ν
  · rintro ⟨n, r, e, -, x⟩
    obtain ⟨k, x⟩ := Option.ne_none_iff_exists'.1 x
    obtain ⟨-, -, -, -, -, a, -, b⟩ := h.sound.records n r e
    have := b k x; have := h.unready e; omega
  · exact fun ⟨_, _, f, ⟨j, hj⟩, a⟩ => h.shut (a j hj) f.opening
  · rintro ⟨l, -, a, b, c⟩
    obtain ⟨j, hj⟩ := honest_signers ok hC ⟨a, b⟩
    simpa [h.none] using c j hj
/-- No position is asked for. -/
theorem ask_none (n : Name) : Book.step C C' Q (.ask n) B = pure (Option.none, B) := by
  unfold Book.step
  split
  · simp only [Book.act]
    cases e : B.records n with
    | none => rfl
    | some r =>
      simp only [Option.elim_some]
      split
      · rw [if_neg (by simp [h.unready e])]
      · rfl
  · rfl
theorem asked (n : Name) : ((ask (.ask n)).serve door.muted G).serve (parties C C' Q) B = pure ((Option.none, G), B) := by
  rw [ask, serve_call, Door.muted, door.step_open (by simp [door]), serve_map, serve_call, parties, h.ask_none]; rfl
/-- A request that releases positions changes nothing. -/
theorem refused (j n toss) {D : List Fp} (hD : D ≠ []) (more) :
    ((ask (.step j n toss D more)).serve door.muted G).serve (parties C C' Q) B = pure ((Option.none, G), B) := by
  obtain ⟨y, D, rfl⟩ := List.exists_cons_of_ne_nil hD
  rw [ask, serve_call, Door.muted]
  rcases door.step_cases (.step j n toss (y :: D) more) G with ⟨w, e⟩ | ⟨_, ⟨⟩, -, e⟩ <;> rw [e]
  · have no : B.lists j n = Option.none := by_contra fun x =>
      let ⟨o, x⟩ := Option.ne_none_iff_exists'.1 x; w _ rfl ⟨_, (h.held.lists j n o x).1, by simp [h.none]⟩
    have : Book.step C C' Q (.step j n toss (y :: D) more) B = pure (Option.none, B) := by
      unfold Book.step; split
      · simp only [Book.act, no, Option.elim_none]
      · rfl
    rw [serve_map, serve_call, parties, this]; rfl
  · rfl
theorem asks_none (n k i) : ((asks n k i).serve door.muted G).serve (parties C C' Q) B = pure ((Option.none, G), B) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [asks, serve_seq, serve_seq, h.asked, pure_bind]; exact ih _
theorem all_refused (S : List p.Party) (n toss) {D : List Fp} (hD : D ≠ []) (more) : ∃ o, ((S.mapM fun j =>
    ask (.step j n toss D more)).serve door.muted G).serve (parties C C' Q) B = pure ((o, G), B) := by
  induction S with
  | nil => exact ⟨[], rfl⟩
  | cons j S ih =>
    obtain ⟨o, ih⟩ := ih
    exact ⟨_, by rw [List.mapM_cons, serve_seq, serve_seq, h.refused j n toss hD, pure_bind, serve_seq, serve_seq, ih]; rfl⟩
theorem last_round (S : List p.Party) (n toss) {D : List Fp} (hD : D ≠ []) (more i) :
    ((rounds S n toss [more] D i).serve door.muted G).serve (parties C C' Q) B = pure ((Option.none, G), B) := by
  obtain ⟨o, e⟩ := h.all_refused (Q := Q) S n toss hD more
  rw [rounds, serve_seq, serve_seq, e, pure_bind, serve_seq, serve_seq, h.asks_none]; rfl
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
include ok hC hf
theorem stays (m : Adversary p α) : Leaves (fun r => Mute C C' r.1.2 r.2) ((m.serve door.muted G).serve (parties C C' Q) B) := by
  have a := door.keeps (I := Held) (h := parties C C' Q) (fun _ _ _ i => Ends.fmap _ fun _ => i) (fun a _ _ i => i.give a)
    (fun x _ _ i w => i.step C' x w) (silent m) h.held
  rw [door.serve_silent] at a
  have b := Ends.served (door.muted_given m G) (parties C C' Q) B
  have c := Ends.serve (I := fun B => B.Sound C C' ∧ Three.Ready C B) (h := parties C C' Q) (fun x B h => by
    rcases x with x | x
    · exact Ends.fmap _ fun _ => h
    · exact step_ready ok hC hf h x) (m.serve door.muted G) ⟨h.sound, h.ready⟩
  exact Ends.mono (Ends.and a (Ends.and b c)) fun _ x => ⟨x.1, x.2.1.trans h.none, x.2.2.1, x.2.2.2⟩
omit h in
/-- No request gives a pass. -/
theorem rounds_none (S : List p.Party) (n toss plan D i) (h : Mute C C' G B) :
    Leaves (fun r => r.1.1 = Option.none) (((rounds S n toss plan D i).serve door.muted G).serve (parties C C' Q) B) := by
  induction plan generalizing D i G B with
  | nil => exact rfl
  | cons more plan ih =>
    rw [rounds, serve_seq, serve_seq]
    refine Ends.after (h.stays ok hC hf _) fun r k => ?_
    rw [serve_seq, serve_seq, k.asks_none, pure_bind]
    exact ih _ _ k
end Mute

theorem Mute.all (h : Mute C C' G s.1) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (m : Adversary p α) :
    All H key C C' Q Γ g (m.serve door.muted G) s fun a t => Mute C C' a.2 t.1 := all_leaves (h.stays ok hC hf m)
/-- A part whose calls pass the gate. -/
theorem all_passes {m : Adversary p α} (hm : Only door.Passes m) {P} (h : All H key C C' Q Γ g m s P) (G : Gate p) :
    All H key C C' Q Γ g (m.serve door.muted G) s fun a t => P a.1 t := fun _ hr => h _ (door.mem_passes hm hr)
theorem passes_ask {x : Call p} (h : door.opens x = none) : Only door.Passes (ask x) := only_call fun _ e => by cases e; exact h
theorem passes_stock (v : Choices p) (k : Public) : Only door.Passes (stock C v k) := by
  simp only [stock]
  repeat' first
    | exact only_pure _
    | exact passes_ask rfl
    | refine only_bind ?_ fun _ => ?_
    | refine only_map _ ?_
    | refine only_forM (fun _ => ?_) _
    | refine only_mapM (fun _ => ?_) _
theorem Bad.move {V W : Vault p} {l} (h : Bad H key Γ V l W) (n : W.nonces = V.nonces) (k : W.kits = V.kits) (c : W.coins = V.coins) :
    Bad H key Γ W l W := by
  obtain ⟨_, _, _, _⟩ := V; obtain ⟨_, _, _, _⟩ := W
  obtain rfl := n; obtain rfl := k; obtain rfl := c
  exact h

section
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) {V : Vault p} {l : Listing p}
include ok hC hf
/-- A list that nobody approves gives no result. Its message is listed, and one Mask on all positions shows its numbers. -/
theorem serve_waits (h : Honest.Ready key l C B) (mu : Mute C C' G B) (sums : List Sums) (plan : List ℕ) :
    All H key C C' Q Γ g ((serveList C key.pub sums l plan).serve door.muted G) (B, V) fun o t => o.1 = none ∧ l.msg ∈ t.1.signed ∧
      (plan = [l.positions.length] → Bad H key Γ V l t.2 ∨ ∃ e ∈ t.1.records l.coin, e.masks.length = l.positions.length) := by
  rw [serveList_eq, serve_seq]
  have late : Only Honest.Late ((l.signers \ C).toList.mapM fun j => ask (.list j l)) := only_mapM (fun j => show Only Honest.Late (ask (.list j l)) from only_call trivial) _
  have pass : Only door.Passes ((l.signers \ C).toList.mapM fun j => ask (.list j l)) :=
    only_mapM (fun j => show Only door.Passes (ask (.list j l)) from passes_ask rfl) _
  refine (((all_passes pass (list_round h) G).and (Mute.all (s := (B, V)) mu ok hC hf _)).and
    (.late (door.only_muted late _) _)).bind fun o s ⟨⟨⟨e, fr, loc, no, sg, toss⟩, mu⟩, kp⟩ => ?_
  simp only [toss]
  rw [serve_seq]
  refine All.bind (M := fun r t => r.1 = none ∧ l.msg ∈ t.1.signed ∧
    (plan = [l.positions.length] → Bad H key Γ V l t.2 ∨ ∃ e ∈ t.1.records l.coin, e.masks.length = l.positions.length))
    ((all_leaves (mu.rounds_none ok hC hf ..)).and (((All.late (door.only_muted (rounds_late ..) _) s).mono fun _ _ k => k.signed sg).and ?_))
    fun r t x => by rw [x.1]; exact .pure ⟨rfl, x.2⟩
  by_cases hp : plan = [l.positions.length]
  swap; · exact fun _ _ x => absurd x hp
  subst hp
  have pos : 0 < l.positions.length := List.length_pos_iff.2 h.form.2.2.1
  have ph : Phase H key Γ V l C B 0 0 0 none s := ⟨kp, fr, ⟨[], fun _ => rfl, loc⟩, no, ⟨le_rfl, Nat.zero_le _⟩, by simp⟩
  rw [List.singleton_append, rounds, serve_seq]
  have pass : Only door.Passes ((l.signers \ C).toList.mapM fun j => ask (.step j l.coin (V.coins l.coin)
      ((List.range' 0 (0 - 0)).map (dAt H key Γ V l)) l.positions.length)) :=
    only_mapM (fun j => show Only door.Passes (ask (.step j l.coin (V.coins l.coin) [] l.positions.length)) from passes_ask rfl) _
  refine ((all_passes pass (step_round (more := l.positions.length) h.key h.some ph (by omega) (by omega)) _).and
    (mu.all ok hC hf _)).bind fun r t ⟨x, mu⟩ => ?_
  rcases x with x | ⟨ph, e⟩
  · exact (x.stays (door.only_muted (only_bind (asks_late ..) fun _ => by split; exacts [trivial, rounds_late ..]) _)).mono fun _ _ b _ => .inl b
  · obtain ⟨tr, -, re⟩ := ph.noted
    refine (all_leaves (P := fun u => u.2 = t.1) ?_).mono fun _ u (b : u.1 = t.1) _ => .inr ⟨_, b ▸ re, by simp⟩
    rw [serve_seq, serve_seq, mu.asks_none, pure_bind]
    dsimp only
    rw [mu.last_round _ _ _ (by rw [e]; simpa using h.form.2.2.1)]
    exact rfl
end

theorem waits : Waits := by
  intro p C C' Q v H key msg msg' h hC hf r hr o B
  obtain ⟨Γ, hr⟩ := mem_run hr
  rw [door.gated_silent] at hr
  have ok := h.1
  have mu₀ : Mute C C' {} ({} : Book p) := ⟨.first rfl rfl, rfl, .first ok hC hf, nofun⟩
  have fin := all_leaves (H := H) (key := key) (Γ := Γ) (g := Vault.answer key) (s := ({}, {})) (mu₀.stays (Q := Q) ok hC hf (coordinate C v msg msg')) _ hr
  suffices All H key C C' Q Γ (Vault.answer key) ((coordinate C v msg msg').serve door.muted {}) ({}, {}) fun o t => msg ∈ t.1.signed ∧
      (v.plan = [v.stock] → AllPicked H key t.2 (v.first key.1.2 o.1.sums msg) → ∃ e ∈ t.1.records 0, e.masks.length = v.stock) ∧ o.1.first = none from
    let ⟨a, b, c⟩ := this _ hr; ⟨a, b, c, fin.unexcused ok h.2.1⟩
  rw [coordinate, serve_seq]
  have first : All H key C C' Q Γ (Vault.answer key) (ask .key) ({}, {}) fun k s =>
      k = some key.pub ∧ s = ({ key := some key.pub, keyed := True }, {}) := fun r hr => by
    rw [MoulinTables.ask, lawWith_call] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp only [parties, Book.step, if_false] at hz
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [law_vault] at hy
    simp only [steered, Honest.beside, Vault.answer, if_pos h.2.2.2.2.2.2.2.2] at hy
    rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact ⟨rfl, rfl⟩
  refine ((all_passes (passes_ask rfl) first _).and (Mute.all (s := ({}, {})) mu₀ ok hC hf _)).bind ?_
  rintro ⟨_, G⟩ _ ⟨⟨rfl, rfl⟩, mu⟩
  obtain ⟨law, st⟩ := stock_run (w := steered H key Γ (Vault.answer key)) (C' := C') (k := key.pub) h.2.2.2.2.2.1 (fun a => (h.2.2.2.2.2.2.2.1 a).1)
    { key := some key.pub, keyed := True } {} ⟨rfl, fun _ _ => ⟨funext fun _ => by simp [free], rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
  have stocked : All H key C C' Q Γ (Vault.answer key) (stock C v key.pub) ({ key := some key.pub, keyed := True }, {}) fun sums s =>
      (sums, s.2) ∈ (lawWith (fun x => steered H key Γ (Vault.answer key) (.inr x)) (stockCalls C v) {}).support ∧ Stocked C v key.pub sums s.1 :=
    fun r hr => ⟨law ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩, st r hr⟩
  dsimp only
  rw [serve_seq]
  refine ((all_passes (passes_stock v _) stocked _).and (mu.all ok hC hf _)).bind fun ⟨sums, G⟩ ⟨B₀, V⟩ ⟨⟨mem, s⟩, mu⟩ => ?_
  have none' : V.shifts = fun _ => none := stock_shifts (fun _ _ => subset_rfl) _ mem
  have ext : Ext Γ V := fun _ _ e => by simp [none'] at e
  have len : (v.first key.1.2 sums msg).positions.length = v.stock := by simp [Choices.first]
  dsimp only
  rw [serve_seq]
  refine ((serve_waits ok hC hf (V := V) (ready_first h s msg) mu sums v.plan).and (.late (door.only_muted (serve_late ..) _) _)).bind
    fun ⟨o, G⟩ t ⟨⟨no, sg, ms⟩, kp⟩ => ?_
  obtain rfl : o = none := no
  refine .pure ⟨sg, fun pl all => ?_, rfl⟩
  rw [len] at ms
  exact (ms pl).resolve_left fun b => not_bad (kp.ext ext) all (Bad.move b kp.nonces kp.kits kp.coins)

end LateApproval.Three
