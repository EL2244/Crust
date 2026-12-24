import Rep3.Protocol.Setup
import Rep3.Protocol.Paths
import Rep3.Protocol.Strings
/-! Parties that follow one list of steps can be compared step by step, whatever the schedule. -/
namespace Faest.Rep3.Three
namespace Nw
variable {E : Setting} {h : List Action} {path : List Op}

def count (path : List Op) (r : Nat) (i j : Party) : Nat := (path.take r).countP fun op => (op.size i j).isSome

theorem count_succ {r} (l : r < path.length) : count path (r + 1) = fun i j => count path r i j + ((opAt path r).size i j).isSome.toNat := by
  funext i j
  rw [count, Paths.take_succ l, List.countP_append, count, List.countP_singleton]
  cases ((opAt path r).size i j).isSome <;> rfl

theorem count_lt {r s i j} (l : r < path.length) (e : ((opAt path r).size i j).isSome) (lt : r < s) : count path r i j < count path s i j := by
  have : count path (r + 1) i j ≤ count path s i j := (List.take_sublist_take_left lt).countP_le
  simp only [count_succ l, e] at this; exact this

theorem drop_eq {r} (l : r < path.length) : path.drop r = opAt path r :: path.drop (r + 1) := by
  rw [List.drop_eq_getElem_cons l]; simp [opAt, l]

theorem round_eq {α} (op : Op) (i x y) (f : Bits → Bits → Proc α) : op.round i x y f =
    .round ((op.size i (i + 2)).map fun _ => x) ((op.size i (i + 1)).map fun _ => y) (op.size (i + 2) i).isSome (op.size (i + 1) i).isSome
      fun a b => if a.length = (op.size (i + 2) i).getD 0 ∧ b.length = (op.size (i + 1) i).getD 0 then f a b else .stop := by
  simp only [Op.round, Len.size_prev, Len.size_next, Len.size_fromPrev, Len.size_fromNext]

/-- `i` has the message `m` from `j` for step `r`. If `j` is honest and sends one, then `honest` holds. -/
structure Got (E : Setting) (h : List Action) (path : List Op) (j i : Party) (r : Nat) (m : Bits) (honest : Prop) : Prop where
  length : m.length = ((opAt path r).size j i).getD 0
  corrupt : E.corrupt = some j → incoming path j i (sentOf h i) r = some m
  honest : E.corrupt ≠ some j → ((opAt path r).size j i).isSome → honest

theorem lockstep {R : Party → Result → Result → Prop} {body body' : Party → Proc Result} (path : List Op)
    (Inv : Nat → Party → Proc Result → Proc Result → Prop) (Msg : Party → Party → Nat → Bits → Prop)
    (start : ∀ i, E.corrupt ≠ some i → Inv 0 i (body i) (body' i))
    (ends : ∀ i p p', Inv path.length i p p' → ∃ a a', p = .done a ∧ p' = .done a' ∧ R i a a')
    (step : ∀ r i p p', r < path.length → E.corrupt ≠ some i → Inv r i p p' → ∃ x y f x' y' f',
      p = (opAt path r).round i x y f ∧ p' = (opAt path r).round i x' y' f' ∧
      (((opAt path r).size i (i + 2)).isSome → Looks E.corrupt (i + 2) x x' ∧ Msg i (i + 2) r x) ∧
      (((opAt path r).size i (i + 1)).isSome → Looks E.corrupt (i + 1) y y' ∧ Msg i (i + 1) r y) ∧
      ∀ a b a' b', Got E h path (i + 2) i r a (Msg (i + 2) i r a) → Got E h path (i + 1) i r b (Msg (i + 1) i r b) →
        (E.corrupt = some (i + 2) → a' = a) → (E.corrupt = some (i + 1) → b' = b) →
        f a b = .stop ∧ f' a' b' = .stop ∨ Inv (r + 1) i (f a b) (f' a' b')) :
    Like R (play E body h) (play E body' h) := by
  let Ch (j i : Party) : Chan := fun n m m' => Looks E.corrupt i m m' ∧ (E.corrupt = some j → m' = m ∧ (sentOf h i)[n]? = some m) ∧
    (E.corrupt ≠ some j → ∀ r, r < path.length → ((opAt path r).size j i).isSome → count path r j i = n → Msg j i r m)
  refine start_like (Ch := Ch) (fun _ _ _ _ _ e => e.1) (fun c j n m e q => ⟨.refl, fun _ => ⟨rfl, q⟩, (absurd e ·)⟩) fun _ i hi => ?_
  suffices ∀ n r p p', r + n = path.length → Inv r i p p' → Match R Ch i (count path r) p p' from this _ 0 _ _ (Nat.zero_add _) (start i hi)
  intro n
  induction n with
  | zero =>
    intro r p p' e inv
    obtain ⟨a, a', rfl, rfl, x⟩ := ends i p p' (e ▸ inv)
    exact .done x
  | succ n ih =>
    intro r p p' e inv
    have l : r < path.length := by omega
    obtain ⟨x, y, f, x', y', f', rfl, rfl, hx, hy, hf⟩ := step r i p p' l hi inv
    have out {j m m'} (s : ((opAt path r).size i j).isSome) (z : Looks E.corrupt j m m' ∧ Msg i j r m) : Ch i j (count path r i j) m m' := by
      refine ⟨z.1, (absurd · hi), fun _ r' l' s' c => ?_⟩
      have := count_lt (s := r') l s
      have := count_lt (s := r) l' s'
      exact (by omega : r = r') ▸ z.2
    have inn {j m m'} (z : if ((opAt path r).size j i).isSome then Ch j i (count path r j i) m m' else m = [] ∧ m' = []) :
        m'.length = m.length ∧ (E.corrupt = some j → m' = m) ∧
          (m.length = ((opAt path r).size j i).getD 0 → Got E h path j i r m (Msg j i r m)) := by
      split at z <;> rename_i s
      · exact ⟨z.1.1.symm, fun c => (z.2.1 c).1, fun e => ⟨e, fun c => (ite_eq_left s).trans (z.2.1 c).2, fun c s => z.2.2 c r l s rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := z
        exact ⟨rfl, fun _ => rfl, fun e => ⟨e, fun _ => ite_eq_right s, fun _ => (absurd · s)⟩⟩
    rw [round_eq, round_eq]
    refine Match.round (opAt path r).size (fun s => out s (hx s)) (fun s => out s (hy s)) fun a a' b b' ha hb => ?_
    have ha := inn ha
    have hb := inn hb
    rw [ha.1, hb.1, ← count_succ l]
    split
    · rename_i z
      rcases hf a b a' b' (ha.2.2 z.1) (hb.2.2 z.2) ha.2.1 hb.2.1 with ⟨s, s'⟩ | inv
      · rw [s, s']; exact .stop
      · exact ih _ _ _ (by omega) inv
    · exact .stop

/-- A party that has both its messages reaches the next step exactly if it accepts that of the corrupt party. -/
theorem reach_step {F : Full} {sent r i m} (x : F.reach sent r i) (l : r < F.path.length)
    (o : ∀ j, j ≠ F.c → ((F.op r).size j i).isSome → F.reach sent r j) (g : F.Gets sent i r m) :
    F.reach sent (r + 1) i ↔ (F.line i r).accepts m = true :=
  ⟨fun ⟨_, _, _, _, g', a⟩ => Option.some.inj (g'.1.symm.trans g.1) ▸ a, fun a => ⟨x, l, o, m, g, a⟩⟩

theorem Got.both {F : Full} {r i a b} {X : Party → Prop} (hc : E.corrupt = some F.c) (hi : E.corrupt ≠ some i)
    (ha : Got E h F.path (i + 2) i r a (X (i + 2))) (hb : Got E h F.path (i + 1) i r b (X (i + 1))) :
    F.Gets (sentOf h) i r (if some F.c = some (i + 2) then a else b) ∧ ∀ j, j ≠ F.c → ((F.op r).size j i).isSome → X j := by
  constructor
  · unfold Full.Gets
    rcases three i F.c with e | e | e <;> rw [e] at hc ⊢
    · exact absurd hc hi
    · rw [ite_eq_right (by simp)]; exact ⟨hb.corrupt hc, hb.length⟩
    · rw [ite_eq_left rfl]; exact ⟨ha.corrupt hc, ha.length⟩
  · intro j n s
    have n : E.corrupt ≠ some j := by rw [hc]; simpa using n.symm
    rcases three i j with rfl | rfl | rfl
    · rw [Len.size_self] at s; cases s
    · exact hb.honest n s
    · exact ha.honest n s

theorem script_like {F G : Full} (hc : E.corrupt = some F.c) (gc : G.c = F.c) (hs : G.seen (sentOf h) = F.seen (sentOf h)) :
    Like (fun i a a' => a = a' ∧ F.reach (sentOf h) F.path.length i) (play E G.body h) (play E F.body h) := by
  have re (r i) : G.reach (sentOf h) r i ↔ F.reach (sentOf h) r i := by
    have := congrArg Option.isSome (congrFun (congrFun hs i) r)
    rw [Bool.eq_iff_iff] at this
    simpa only [Full.seen, Option.isSome_ite] using this
  have se {r i} (x : F.reach (sentOf h) r i) := congrFun (congrFun hs i) r
  replace se {r i} (x : F.reach (sentOf h) r i) := Prod.mk.inj (Option.some.inj
    (((ite_eq_left ((re r i).2 x)).symm.trans (se x)).trans (ite_eq_left x)))
  refine lockstep F.path (fun r i p p' => F.reach (sentOf h) r i ∧ G.path.take r = F.path.take r ∧
    p = scripted (some F.c) i (G.line i) (G.path.drop r) r ∧ p' = scripted (some F.c) i (F.line i) (F.path.drop r) r)
    (fun j _ r _ => F.reach (sentOf h) r j) (fun i hi => ⟨fun e => hi (e ▸ hc), rfl, gc ▸ rfl, rfl⟩) ?_ ?_
  · rintro i _ _ ⟨x, -, rfl, rfl⟩
    rw [List.drop_length, List.drop_eq_nil_of_le (by simpa using (se x).1)]
    exact ⟨_, _, rfl, rfl, rfl, x⟩
  rintro r i _ _ l hi ⟨x, t, rfl, rfl⟩
  have l' : r < G.path.length := (List.getElem?_eq_some_iff.1 ((se x).1.trans (Paths.getElem?_opAt l))).1
  have op : opAt G.path r = opAt F.path r := by simp only [opAt, List.getD_eq_getElem?_getD, (se x).1]
  have msg := (se x).2
  simp only [Full.op, op, gc] at msg
  rw [drop_eq l, drop_eq l', op]
  refine ⟨_, _, _, _, _, _, rfl, rfl, fun _ => ⟨⟨by simp, fun e => ?_⟩, x⟩, fun _ => ⟨⟨by simp, fun e => ?_⟩, x⟩, fun a b a' b' ha hb ea eb => ?_⟩
  · rwa [Option.some.inj (hc.symm.trans e), Len.size_prev] at msg
  · rwa [Option.some.inj (hc.symm.trans e), Len.size_next] at msg
  obtain ⟨g, o⟩ := Got.both (X := F.reach (sentOf h) r) hc hi ha hb
  have em : (if some F.c = some (i + 2) then a' else b') = if some F.c = some (i + 2) then a else b := by
    rcases three i F.c with e | e | e <;> rw [e] at hc ⊢
    · exact absurd hc hi
    · simp [eb hc]
    · simp [ea hc]
  rw [em]
  generalize (if some F.c = some (i + 2) then a else b) = m at g
  have f := reach_step x l o g
  have f' := reach_step (m := m) ((re r i).2 x) l' (by simpa only [Full.op, op, gc, re] using o)
    (by simpa only [Full.Gets, incoming, Full.op, op, gc, t] using g)
  rw [re] at f'
  by_cases z : F.reach (sentOf h) (r + 1) i
  · exact .inr ⟨z, by rw [Paths.take_succ l, Paths.take_succ l', t, op], ite_eq_left (f'.1 z), ite_eq_left (f.1 z)⟩
  · exact .inl ⟨ite_eq_right (z ∘ f'.2), ite_eq_right (z ∘ f.2)⟩

end Nw

theorem scriptStep : ScriptStep := fun _ _ _ hc =>
  ⟨fun _ gc hs => (Nw.script_like hc gc hs).eq fun _ _ _ => And.left,
   fun _ _ e => ((Nw.script_like hc rfl rfl).output e).elim fun _ => And.right⟩

end Faest.Rep3.Three
