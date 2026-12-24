import MoulinBinary.Time
import MoulinBinary.Replace
import Processor.TrFacts
import Lang.Erase
/-! Constant time from InPlace. -/
namespace Threshold.Processor
open Lang

theorem open_replace (G) (t : Events) : ∀ t' : Events, t.map open_ = t'.map open_ →
    (replace G t).map open_ = (replace G t').map open_ := by
  fun_induction replace G t with
  | case1 l d p n t ih =>
    intro t' h
    match t', h with
    | [_], h => simp at h
    | x :: y :: t', h =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain rfl : x = .leak l := by cases x <;> simp_all [open_]
      obtain rfl : y = .hash d p n := by cases y <;> simp_all [open_]
      rw [replace, List.map_append, List.map_append, ih _ h.2.2]
  | case2 e t hn ih =>
    intro t' h
    match t', h with
    | x :: t', h =>
      obtain ⟨a, b⟩ := List.cons.inj h
      rw [replace, List.map_cons, List.map_cons, a, ih _ b]
      intro l d p n u e1 e2
      subst e1 e2
      match t, b with
      | y :: t, b =>
        refine hn l d p n t (by cases e <;> simp_all [open_]) ?_
        have := (List.cons.inj b).1
        cases y <;> simp_all [open_]
  | case3 => intro t' h; obtain rfl := List.map_eq_nil_iff.1 h.symm; rfl

theorem keeps_open : Lang.Keeps open_ := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
/-- The erased run rebuilds the trace from its marks, and reads nothing after them. -/
theorem erase_open {p : Proc} (hp : p.entryChecked = true) (O : Oracle) (pub sec inp msg priv coins : Bytes) (t : Events)
    (e : t = trace O p [pub, sec, inp, msg, priv, coins]) (hn : Ev.fault ∉ t) (rest : Lang.Seen) :
    ((eraseEntry p pub inp msg sec.length priv.length coins.length).feedO O ((noLeak t).map open_ ++ rest)).1 = t.map open_ := by
  simp only [Proc.entryChecked, Bool.and_eq_true] at hp
  cases hfit : p.head.fits 0 ([pub, sec, inp, msg, priv, coins].map (·.length)) with
  | false => rw [e, trace_of_not_fits O p _ hfit] at hn; simp at hn
  | true =>
    have hl : Low (p.head.env true) (p.head.frame [] ([pub, sec, inp, msg, priv, coins].map (·.toArray)))
        (p.head.frame [] ([pub, .replicate sec.length 0, inp, msg, .replicate priv.length 0, .replicate coins.length 0].map (·.toArray))) :=
      Low.frame _ (SameLow.nil _ _) ⟨rfl, fun i hi => by
        have hi : (p.head.env true).arr i = false := by simpa using hi
        match i with
        | 0 | 2 | 3 | _ + 6 => rfl
        | 1 => rw [hp.1.1.2] at hi; cases hi
        | 4 => rw [hp.1.2] at hi; cases hi
        | 5 => rw [hp.2] at hi; cases hi⟩ (by simp)
    obtain ⟨ev, e', h⟩ := Sims.exec (O := O) keeps_open p.body _ _ hp.1.1.1 hl []
    obtain rfl : t = ev := by rw [e, trace_of_fits O p _ hfit]; exact e'
    split at h
    · obtain ⟨b, -, h⟩ := h
      simpa [eraseEntry, erase] using h (fun _ => .done) rest
    · exact h hn _ rest

variable {ε : Type} {B : Binary ε} {code : ε → Proc} {bare : ε → Prop} {F}
theorem steady (h : InPlace B code bare F) (hp : ∀ e, (code e).entryChecked = true) : Steady B code bare := by
  intro e P pub inp msg sec sec' priv priv' coins coins' junk junk' s s' O hb hl ins ins' r r' hn same
  obtain ⟨G, h⟩ := h
  have a := erase_open (hp e) keccakOracle pub sec inp msg priv coins _ rfl hn.1 []
  have b := erase_open (hp e) keccakOracle pub sec' inp msg priv' coins' _ rfl hn.2 []
  rw [hl.1, hl.2.1, hl.2.2] at a
  have k : (trace keccakOracle (code e) ins).map open_ = (trace keccakOracle (code e) ins').map open_ :=
    a.symm.trans ((congrArg (fun x => (Sim.feedO keccakOracle _ (x ++ [])).1) same).trans b)
  have z : bare e → ins.take 2 = [[], []] := fun y => by simp only [ins, (hb y).1, (hb y).2]; rfl
  have z' : bare e → ins'.take 2 = [[], []] := fun y => by
    have : sec' = [] := List.eq_nil_of_length_eq_zero (by rw [← hl.1, (hb y).2]; rfl)
    simp only [ins', (hb y).1, this]; rfl
  have feed : ∀ (T : Tr) (t : Events), (T.feed t).1.map open_ = (T.feed (t.map open_)).1 := fun T t => by
    rw [feed_map open_ (fun _ => rfl) fun x h l => by cases x <;> first | exact absurd rfl (h _) | exact nofun]
  rw [((h e P ins junk s O { r with } z).2 hn.1).1, ((h e P ins' junk' s' O { r' with } z').2 hn.2).1]
  refine open_replace _ _ _ ?_
  rw [((h e P ins junk s _ { r with } z).1 hn.1).2, ((h e P ins' junk' s' _ { r' with } z').1 hn.2).2, feed, feed, k]
  show (Tr.feed (F e P (ins.map (·.length))) _).1 = (Tr.feed (F e P (ins'.map (·.length))) _).1
  rw [show ins.map (·.length) = ins'.map (·.length) by simp [ins, ins', hl.1, hl.2.1, hl.2.2]]
theorem served (h : ∃ H : Caller ε, H.Ok B code) : Served B code := fun H p hp => by
  classical
  obtain ⟨G, hG⟩ := h
  refine ⟨⟨fun e l => if p e l then H.place e l else G.place e l, fun e i => if p e (i.map (·.length)) then H.start e i else G.start e i,
    fun e i => if p e (i.map (·.length)) then H.junk e i else G.junk e i⟩, fun e ins a b => ?_, fun e ins k => ?_⟩
  · by_cases k : p e (ins.map (·.length))
    · simpa only [Caller.call, k, if_true] using hp e ins k fun x hx => (a x hx).2
    · simpa only [Caller.call, k, if_false] using hG e ins a b
  · simp only [Caller.call, k, if_true, and_self]

end Threshold.Processor
