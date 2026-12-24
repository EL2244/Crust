import Common.Hops.Proof.Basic
import Common.Tools.Prog
import MoulinUnaided.Proof.Whole.Channels.PadGood
import MoulinUnaided.Whole.Pads
open MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Common.Hop (leaves_bind leaves_true leaves_map)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {s s' : Box.State G} {a b : Request G} {r c : ℕ} {j : Party G} {u : Run G} {L : Seen G}

structure Waved (x : Call G) (s : Box.State G) (m : Msg) (s' : Box.State G) (c : ℕ) (b : Request G) (y : Option Msg) : Prop where
  good : Good s'
  runs : s'.runs = s.runs
  moved : ∀ {β : Type} (f : Request G → β), moved x (s'.requests.map f) = some (f b)
  here : s'.requests[c]? = some b
  other : ∀ c' ≠ c, s'.requests[c']? = s.requests[c']?
  old : ∀ a ∈ s.requests[c]?, a.party = b.party ∧ a.run = b.run
  due : due b m = y
  fresh : b.seen ∉ s.requests[c]?.elim [] steps
  steps : steps b = s.requests[c]?.elim [] steps ++ (y.map fun _ => b.seen).toList
  outs : (∃ v, m = .cover v ∧ y = some m ∧ outs b = s.requests[c]?.elim [] outs) ∨
    m = .quiet ∧ outs b = s.requests[c]?.elim [] outs ++ (y.map (b.seen, ·)).toList
def Went (x : Call G) (s : Box.State G) (o : Option Msg × Box.State G) : Prop :=
  Put s o.2 ∧ (o.1 = none ∨ ∀ (β : Type) (l : List β), moved x l = none) ∨ ∃ m c b y, o.1 = some m ∧ Waved x s m o.2 c b y
def Tried (x : Call G) (s : Box.State G) (o : Option (Msg × Box.State G)) : Prop := ∀ p ∈ o, Went x s (some p.1, p.2)
theorem leaves_mono {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by induction p with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_any {Q : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind (leaves_true p) fun a _ => h a
theorem went_inRun {x : Call G} {f : Run G → X (Option (Msg × Box.State G))}
    (h : ∀ u, s.runs[r]? = some u → Leaves (Tried x s) (f u)) : Leaves (Went x s) (s.inRun r f) := by
  have k (p : X _) (hp : Leaves (Tried x s) p) : Leaves (Went x s) (s.tried p) :=
    leaves_bind hp fun o ho => by cases o; exacts [.inl ⟨.refl, .inl rfl⟩, ho _ rfl]
  unfold State.inRun
  rcases e : s.runs[r]? with _ | u
  exacts [k _ nofun, k _ (h u e)]
def Puts (s : Box.State G) (o : Option (Msg × Box.State G)) : Prop := ∀ p ∈ o, Put s p.2
section
variable (hi : (s.place r j).stage ≠ .idle) (hs : ∀ d dw pool, (s.place r j).stage ≠ .serving d dw pool)
include hi hs
theorem put_put {m : PartyRun G} (hc : Calm m.seen) : Put s (s.put r j m) :=
  ⟨rfl, rfl, .inr ⟨r, j, m, rfl, hc, hi, hs⟩, fun _ _ _ _ _ => .rfl⟩
theorem put_echo {m : PartyRun G} {x} (hc : Calm m.seen) : Put s (s.echo r j m x) :=
  ⟨rfl, rfl, .inr ⟨r, j, m, rfl, hc, hi, hs⟩, fun _ _ _ _ hL =>
    List.mem_cons.trans (or_iff_right fun e => hL (by cases e; exact hc))⟩
theorem put_store {key} (hc : Calm L) : Put s (s.store r j L key) :=
  let h := put_echo hi hs (m := ⟨L, .stored key⟩) (x := none) hc; ⟨h.1, h.2, h.3, h.4⟩
theorem puts_ite {p : Prop} {_ : Decidable p} {y : Msg × Box.State G} (h : p → Put s y.2) : Puts s (if p then some y else none) := by
  split_ifs with hp
  exacts [fun _ e => by cases e; exact h hp, nofun]
theorem puts_after (hc : Calm L) (y yq) (k : Then G) : Leaves (Puts s) (s.after r j u L y yq k) := by
  cases k with
  | rho => exact fun _ _ _ e => by cases e; exact put_put hi hs hc
  | tee => exact puts_ite hi hs fun _ => put_store hi hs hc
  | serve => exact fun _ e => by cases e; exact put_put hi hs hc
  | weights => exact fun _ _ e => by cases e; exact put_echo hi hs hc
  | tie => exact puts_ite hi hs fun _ => put_echo hi hs hc
end
theorem Puts.tried {x : Call G} {p : X _} (h : Leaves (Puts s) p) (hx : ∀ (β : Type) (l : List β), moved x l = none) :
    Leaves (Tried x s) p := leaves_mono h fun _ ho p hp => .inl ⟨ho p hp, .inr hx⟩
theorem Waved.of_begin (I : Good s) {ts m d dw pool P key x v} (hw : s'.requests = s.requests ++ [b])
    (hu : s.runs[b.run]? = some (.batch P key)) (hs : (s.place b.run b.party).stage = .serving d dw pool) (h1 : ts.Nonempty)
    (h2 : ∀ i ∈ ts, (pool.attempts i).isSome) (hb : b.start = .request ts m :: (s.place b.run b.party).seen) (e₁ : b.attempts = .two x)
    (e₂ : b.seen = b.start) (o₂ : b.out2 = some v) (o₃ : b.out3 = none) (o₄ : b.out4 = none)
    (hr : s'.runs = s.runs) (ht : s'.tags = (b.party, b.run, b.start, none) :: s.tags)
    (hm : s'.place = update s.place b.run (update (s.place b.run) b.party ⟨(s.place b.run b.party).seen,
      .serving d dw { pool with attempts := fun i => if i ∈ ts then none else pool.attempts i }⟩)) :
    Waved (.net r j (.request ts m)) s .quiet s' s.requests.length b (some (.digits v)) := by
  have o : PadLayer.outs b = [(b.start, .digits v)] := by simp only [PadLayer.outs, o₂, o₃, o₄]; rfl
  refine ⟨(I.begin hu hs h1 h2 hb (.two e₁ e₂ o₂ o₃ o₄) (by rw [keys, o]; rfl) hr hw ht hm).1, hr, fun f => ?_,
    hw ▸ List.getElem?_concat_length, fun c' hc => ?_, ?_, by rw [PadLayer.due, e₂, hb, o₂]; rfl, ?_, ?_, .inr ⟨rfl, ?_⟩⟩
  · simp only [hw, PadLayer.moved, List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton,
      Option.some_or]
  · rw [hw]
    rcases lt_or_gt_of_ne hc with h | h
    exacts [List.getElem?_append_left h, by rw [List.getElem?_eq_none h.le, List.getElem?_eq_none (by simp; omega)]]
  all_goals rw [List.getElem?_eq_none le_rfl]
  exacts [nofun, nofun, by rw [PadLayer.steps, keys, o, e₂, hb]; rfl, by rw [o, e₂]; rfl]
theorem went_begin (I : Good s) {P key d dw pool ts m} (hu : s.runs[r]? = some (.batch P key))
    (hs : (s.place r j).stage = .serving d dw pool) :
    Leaves (Tried (.net r j (.request ts m)) s) (s.begin r j (.batch P key) key (s.place r j).seen d dw pool ts m) := by
  unfold State.begin
  dsimp only
  generalize (if lead (Run.batch P key).parties = some j then #ts else 0) = n
  split_ifs with h
  swap; · exact nofun
  refine leaves_any _ fun mu p e => ?_
  cases e
  exact .inr ⟨_, _, _, _, rfl, .of_begin I rfl hu hs h.1 h.2.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
theorem went_step (I : Good s) (hu : s.runs[r]? = some u) (x : Item G) : Leaves (Tried (.net r j x) s) (s.step r j u x) := by
  have hc := I.calm r j
  unfold State.step
  dsimp only
  split
  case h_8 hs => exact went_begin I hu hs
  case h_10 => exact nofun
  all_goals
    rename_i hs
    have hi : (s.place r j).stage ≠ .idle := by rw [hs]; nofun
    have hn : ∀ d dw pool, (s.place r j).stage ≠ .serving d dw pool := by rw [hs]; nofun
    refine Puts.tried ?_ fun _ _ => rfl
  · exact fun _ e => by cases e; exact put_put hi hn (hc.cons (fun _ _ h => by cases h))
  · exact fun _ e => by cases e; exact put_echo hi hn (hc.cons (fun _ _ h => by cases h))
  · exact fun _ e => by cases e; exact put_put hi hn (hc.cons (fun _ _ h => by cases h))
  · exact fun _ e => by cases e; exact put_echo hi hn (hc.cons (fun _ _ h => by cases h))
  · exact puts_ite hi hn fun _ => put_echo hi hn (hc.cons (fun _ _ h => by cases h))
  · split_ifs
    exacts [puts_after hi hn (hc.cons (fun _ _ h => by cases h)) _ _ _, nofun]
  · exact puts_ite hi hn fun _ =>
      let h := put_put hi hn (m := ⟨_, .done⟩) (hc.cons (x := .echo) fun _ _ h => by cases h); ⟨h.1, h.2, h.3, h.4⟩
  · exact fun _ e => by cases e; exact put_put hi hn hc
theorem puts_follow (I : Good s) (L : Seen G) : Leaves (Puts s) (s.follow r j u L) := by
  have hc := I.calm r j
  unfold State.follow
  split
  case h_3 => exact nofun
  all_goals
    rename_i hs
    have hi : (s.place r j).stage ≠ .idle := by rw [hs]; nofun
    have hn : ∀ d dw pool, (s.place r j).stage ≠ .serving d dw pool := by rw [hs]; nofun
  · split_ifs
    exacts [fun _ _ e => by cases e; exact put_put hi hn fun _ _ => by simp, nofun]
  · exact puts_ite hi hn fun h => put_store hi hn
      ((((h.1 ▸ hc).cons (fun _ _ h => by cases h)).cons (fun _ _ h => by cases h)).cons (fun _ _ h => by cases h))
theorem Waved.of_turn (I : Good s) {x m y} (ha : s.requests[c]? = some a) (hw : s'.requests = s.requests.set c b) (e₁ : b.party = a.party)
    (e₂ : b.run = a.run) (e₃ : b.start = a.start) (e₄ : b.seen = x :: a.seen) (hf : Form b) {l : List (Seen G)} (hk : keys b = keys a ++ l)
    (hr : s'.runs = s.runs) (hm : s'.place = s.place)
    (ht : s'.tags = l.map (fun L => (a.party, a.run, L, none)) ++ s.tags) (hd : PadLayer.due b m = y)
    (hs : PadLayer.steps b = PadLayer.steps a ++ (y.map fun _ => b.seen).toList) (ho : (∃ v, m = .cover v ∧ y = some m ∧ PadLayer.outs b = PadLayer.outs a) ∨
      m = .quiet ∧ PadLayer.outs b = PadLayer.outs a ++ (y.map (b.seen, ·)).toList) : Waved (.turn c x) s m s' c b y := by
  have here : s'.requests[c]? = some b := hw ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨I.turn ha e₁ e₂ e₃ hf hk hr hm hw ht, hr, fun f => by rw [PadLayer.moved, List.getElem?_map, here]; rfl, here,
    fun c' hc => hw ▸ List.getElem?_set_ne hc.symm, fun _ e => ?_, hd, fun h => ?_, ha ▸ hs, ha ▸ ho⟩
  · cases ha.symm.trans e; exact ⟨e₁.symm, e₂.symm⟩
  · rw [ha] at h
    simpa [e₄] using ((I.shape a (List.mem_of_getElem? ha)).of_step h).2.1.length_le
theorem went_turn (I : Good s) (ha : s.requests[c]? = some a) (x : Item G) : Leaves (Tried (.turn c x) s) (s.turn u c a x) := by
  have S := I.shape a (List.mem_of_getElem? ha)
  obtain ⟨ts, m, L, -, -, -, e, -⟩ := S.start
  unfold State.turn
  dsimp only
  split
  case h_4 => exact nofun
  all_goals rename_i ht; cases S.form <;> rename_i h0 h1 h2 h3 h4 <;> cases ht.symm.trans h0
  · refine leaves_any _ fun picks p hp => ?_
    split_ifs at hp <;> cases hp
    · exact .inr ⟨_, c, _, none, rfl, .of_turn I ha rfl rfl rfl rfl rfl (.ended rfl (by rw [← h1]) h2 h3 h4) (List.append_nil _).symm
        rfl rfl rfl (by simp only [due, h3]; rfl) (by simp only [steps, keys, outs, h1, e]; simp)
        (.inr ⟨rfl, (List.append_nil _).symm⟩)⟩
    · exact .inr ⟨_, c, _, _, rfl, .of_turn I ha rfl rfl rfl rfl rfl (.three rfl (by rw [← h1]) h2 rfl h4) (l := [_])
        (by simp only [keys, outs, h3, h4]; simp) rfl rfl rfl rfl (by simp only [steps, keys, outs, h1, h3, h4, e]; simp [due])
        (.inr ⟨rfl, by simp only [outs, h3, h4]; simp [due]⟩)⟩
  · intro p hp
    cases hp
    exact .inr ⟨_, c, _, _, rfl, .of_turn I ha rfl rfl rfl rfl rfl (.four rfl (by rw [← h1]) h2 (h1 ▸ h3) rfl) (l := [_])
      (by simp only [keys, outs, h4]; simp) rfl rfl rfl rfl (by simp only [steps, keys, outs, h1, h4]; simp [due])
      (.inr ⟨rfl, by simp only [outs, h4]; simp [due]⟩)⟩
  · intro p hp
    cases hp
    exact .inr ⟨_, c, _, _, rfl, .of_turn I ha rfl rfl rfl rfl rfl (.done rfl (by rw [← h1]) h2 h3 (h1 ▸ h4)) (List.append_nil _).symm
      rfl rfl rfl rfl (by simp only [steps, h1]; simp [keys, outs, due]) (.inl ⟨_, rfl, rfl, rfl⟩)⟩
theorem went_net (I : Good s) (r j x) : Leaves (Went (.net r j x) s) (Box.answer (.net r j x) s) :=
  went_inRun fun _ hu => went_step I hu x
theorem went_wave (I : Good s) (c y) : Leaves (Went (.turn c y) s) (Box.answer (.turn c y) s) := by
  rw [Box.answer, State.inRequest]
  rcases e : s.requests[c]? with _ | a
  exacts [.inl ⟨.refl, .inl rfl⟩, went_inRun fun u _ => went_turn I e y]
theorem put_relay (I : Good s) (r j L) : Leaves (Put s ·.2) (Box.answer (.relay r j L) s) :=
  leaves_mono (went_inRun (x := .look) fun _ _ => Puts.tried (puts_follow I L) fun _ _ => rfl) fun _ h =>
    h.elim (·.1) fun ⟨_, _, _, _, _, h⟩ => nomatch h.moved id
end MoulinUnaided.Whole.PadLayer
