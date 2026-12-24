import KeyMoves.Bytes.Proof.RepairKit
import KeyMoves.Bytes.Proof.LoadsKit
import KeyMoves.Bytes.Proof.CoreFlatAhead

/-! # Bytes and symbols: a request that waits for its answer -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {S : Term T → Prop} {u v : Store F} {b : Book F} {s s' : State (On T)}
  {tr : List (State (On T))} {k : ℕ → T.V} {p n j z d d' : ℕ} {q q' : Request (On T)} {K : Com (On T)} {ct ct' : Ct (On T)}
namespace Case
/-- Request `n` of the place at line `j` of `K` waits in both states. -/
structure Waits (X : Case F) (b : Book F) (s s' : State (On T)) (p n : ℕ) (K : Com (On T)) (j : ℕ) (q : Request (On T)) (z : ℕ) (q' : Request (On T)) : Prop where
  sits : X.Sits s s' p K j
  asked : (s'.place p).asked n = some (q', z % 256)
  req : X.Stays b (·.request X.G q) q'
  side : q'.K = X.G.com q.K
  secret : q'.ct.secret = .kept p (X.G.com q.K) (z % 256) (z / 256)
  cap : z / 256 < F.cap
  has : b.Has (.cap q'.ct.secret)
  target : q'.ct.target = X.G.ekIn q.K ((q.K.line (z % 256)).getD (0, 0)).1
  named : X.G.host q'.K (z % 256) = none → F.n ≤ q'.ct.target ∧ s'.Knows X.G.D q'.ct.secret
  good : X.G.host q'.K (z % 256) ≠ none → z % 256 ∉ q'.K.bad X.G.D
  own : q.K = K → q'.K.line q'.asker = some (p, p)
  other : q.K ≠ K → q'.K.line q'.asker = none
theorem waits (h : X.Base C k u s s' tr) (sits : X.Sits s s' p K j) :
    Option.Rel (fun y y' => y'.2 = y.2 % 256 ∧ X.Waits u.book s s' p n K j y.1 y.2 y'.1) ((s.place p).asked n) ((s'.place p).asked n) := by
  refine rel_mono (rel_eqs ((h.rel.place p).asked n)) ?_
  rintro ⟨q, z⟩ ⟨q', _⟩ ⟨-, e, (rfl : _ = z % 256), req, sec, cap⟩
  obtain ⟨side, -, hc, -⟩ := request_parts req h.fine
  obtain ⟨ok, asker, ⟨x, line, tg⟩, -⟩ := h.trace.asked_ok List.mem_cons_self e sits.seat'
  dsimp only at *
  have line' := line
  rw [side, X.G.com_line] at line'
  obtain ⟨x₀, l₀, rfl⟩ := Option.map_eq_some_iff.1 line'
  refine ⟨rfl, sits, e, req, side, side ▸ sec, cap, (has_cap hc h.fine sec).1, by rw [tg, l₀]; rfl, fun no => ?_, fun yes => ?_, fun c => ?_, fun c => ?_⟩
  · have := X.G.unowned (X.G.com_ok.1 (side ▸ ok)) (X.G.host_none.1 (side ▸ no)) l₀
    refine ⟨by rw [tg, this]; exact Nat.le_add_right .., ?_⟩
    rw [sec]; simp [State.Knows, knows, Option.mem_def.1 line, this]
  · obtain ⟨r, o⟩ := Option.ne_none_iff_exists'.1 yes
    obtain ⟨a, lt⟩ := X.G.host_iff.1 o
    simp [Com.bad, a, lt]
  · rw [asker, side, c, if_pos rfl]; exact (h.trace.seat_ok List.mem_cons_self sits.seat').2.1
  · rw [asker, side, if_neg (mt X.G.com_inj.eq_iff.1 c)]; rfl
namespace Waits
theorem up (h : X.Waits u.book s s' p n K j q z q') (le : u.book ≤ b) : X.Waits b s s' p n K j q z q' := { h with req := h.req.up le, has := h.has.up le }
theorem honest (h : X.Waits b s s' p n K j q z q') : (X.G.host q'.K q'.asker).isSome ↔ q.K = K :=
  ⟨fun a => by_contra fun c => by simp [Scene.host, h.other c] at a, fun c => by rw [X.G.host_iff.2 ⟨h.own c, h.sits.lt⟩]; rfl⟩
theorem encaps (h : X.Waits u.book s s' p n K j q z q') (base : X.Base C k u s s' tr) (nx : X.Next S u v) : X.Gives S v (encaps X.G.P p K q.K (z % 256) (z / 256))
    (⟨0, .own (X.str (.cap q'.ct.secret))⟩, .own (X.secret q'.ct.secret)) fun _ => True := by
  have has := h.secret ▸ h.has
  rw [h.secret]
  exact (encaps_gives h.sits.lt h.cap ⟨.inl (has.up nx.le), fun x e => .inl ⟨has.up nx.le, nx.links _ _ (base.linked.slot p K j _ _ _ x h.sits.seat' e has)⟩⟩).mono
    fun _ _ _ => trivial
theorem under (h : X.Waits b s s' p n K j q z q') (f : X.Fine b) (t a) : X.Under b (.own (X.secret q'.ct.secret)) (.answer q' t a) (X.tagKey q'.ct.secret) := by
  have aim : X.G.aim (X.G.H (.answer q' t a)) = some (if X.G.IsSlot q'.ct.secret then q'.ct.secret else .common) := by simp only [Scene.aim, Scene.word_H]
  unfold tagKey; split <;> rename_i c
  exacts [under_base (stays_base h.has f.toFit) (by rw [aim, if_pos c]), under_common (by rw [aim, if_neg c])]
theorem word (h : X.Waits b s s' p n K j q z q') (f : X.Fine b) {a a'} (ha : X.Stays b (·.answer X.G (q.K = K) a) a') :
    X.Word b (.answer q (a.ct.map fun _ => X.G.P.ek p) a) (.answer q' (a'.ct.map fun _ => p) a') := fun c l g => by
  obtain ⟨e₁, e₂, -⟩ := request_parts h.req f
  simp only [Book.word, (h.req c l g :), ← e₁, ← e₂, h.honest, (ha c l g :), Option.map_map, Function.comp_def, X.G.ekOf_ek h.sits.lt]
  rw [← ha c l g]; simp only [Book.answer, Option.map_map, Function.comp_def]
end Waits
variable {m : ℕ} (h : X.Waits b s s' p n K j q z q') (f : X.Fine b) (own : q.K = K) (hd : X.Name b d d') (hc : X.Stays b (·.ct X.G ⟨0, .own m⟩) ct') [Easy S]
  (le : b ≤ v.book)
include h f own hd hc le
theorem file_pad : X.Gives S v (Bytes.value (.own (X.secret (ct'.open p))) (.cellPad q ((q.K.line (z % 256)).getD (0, 0)).1 d ⟨0, .own m⟩))
    (X.t (some (ct'.open p), X.G.H (.cellPad q' q'.ct.target d' ct'))) fun _ => True :=
  value_gives (fun c l g => by simp only [Book.word, h.target, h.req c (le.trans l) g, hd c (le.trans l) g, hc c (le.trans l) g])
    (under_base ((stays_open hc f h.sits.lt).up le) (by simp [Scene.aim, X.G.recv_line (h.own own) h.sits.lt]))
theorem file_stream : X.Gives S v (prf (.own (X.secret (ct'.open p))) (.saltPad q ((q.K.line (z % 256)).getD (0, 0)).1 d ⟨0, .own m⟩))
    (X.own (.prf (ct'.open p) (X.G.H (.saltPad q' q'.ct.target d' ct')))) (·.Has (.key (.prf (ct'.open p) (X.G.H (.saltPad q' q'.ct.target d' ct'))))) :=
  (prf_gives (fun c l g => by simp only [Book.word, h.target, h.req c (le.trans l) g, hd c (le.trans l) g, hc c (le.trans l) g])
    (under_base ((stays_open hc f h.sits.lt).up le) (by simp [Scene.aim, X.G.recv_line (h.own own) h.sits.lt]))).mono fun _ _ a => a.1
omit h f own hd hc le
/-- Under the stream `x` the bytes `w` open to the first key of `w'`. -/
def Opened (X : Case F) (S : Term T → Prop) (b : Book F) (x : KeyMoves.Key (On T)) (w w' : Wrap (On T)) : Prop := w'.stream = x ∧ ∀ v : Store F, b ≤ v.book →
  v.book.Has (.key x) → ∃ l, X.Gives S v (cover (X.own x) w.keys) l fun c => Option.Rel (X.Key c) l.head? w'.keys.head?
omit [Easy S] in
theorem opened_raw {x} {w w' : Wrap (On T)} (st : w'.stream = x) (pads : ∀ y ∈ w.keys.zipIdx, b.Has (.pad x y.2))
    (keys : List.Forall₂ (fun y c => X.Key b (.own (Bytes.bits y.1 ^^^ X.str (.pad x y.2))) c) w.keys.zipIdx w'.keys) : X.Opened S b x w w' := by
  refine ⟨st, fun v le has => ⟨_, (Gives.mapM (j := fun y => Bytes.xor y.1 (.own (X.str (.pad x y.2)))) (Q := fun _ _ => True) (fun _ => .true) fun u' n y m =>
    (pad_old (key_of (has.up n.le) n.wf.fit) ((pads y m).up (le.trans n.le))).map _).mono fun u' n _ => ?_⟩⟩
  generalize w.keys.zipIdx = l, w'.keys = l' at keys
  cases keys with
  | nil => exact .none
  | cons a _ => exact .some (a.up (le.trans n.le))
omit [Easy S] in
theorem opened_sent {x y} {w : Wrap (On T)} (h : X.Stays b (·.wrap X.G w) ⟨x, [y]⟩) (nj : ∀ c, x ≠ junk c) (made : Made y) : X.Opened S b x w ⟨x, [y]⟩ := by
  refine ⟨rfl, fun v le has => ⟨[X.own y], .intro fun wf f => ?_⟩⟩
  have e := h _ le f
  rcases wrap_cases (X := X) (b := v.book) w with c | c <;> rw [show v.book.wrap X.G w = _ from e] at c
  · exact (nj _ (congrArg Wrap.stream c)).elim
  obtain ⟨-, -, len, c⟩ := c
  obtain ⟨_, _ | ⟨a, _ | _⟩⟩ := w <;> simp at len
  obtain ⟨d, rfl, found⟩ := c 0 a y rfl rfl
  have cov := f.find_has found
  rw [show cover (F := F) (X.own x) [.own d] = (fun a => [Bytes.xor (.own d) (.own a)]) <$> Bytes.str (.pad (Bytes.bits (X.own x)) 0) by simp [cover]]
  refine ((pad_covered (key_of has f.toFit) cov).map _).eq ?_ |>.mono fun u' n _ => .some (key_of (((f.shape _ cov).2.2.2.2.2 made).up n.le) n.wf.fit)
  rw [f.find_str found, Bytes.xor, Bytes.bits, Bytes.bits, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  cases y <;> first | rfl | exact made.elim
omit [Easy S] in
theorem Says.mapRel {α A : Type} {i e} {l : List A} {g : A → Tr F α} {R : A → α → Book F → Prop} (up : ∀ x a, Up (R x a))
    (h : ∀ e', e.book ≤ e'.book → ∀ x ∈ l, X.Says C i b s' e' (g x) fun a e'' => R x a e''.book) :
    X.Says C i b s' e (l.mapM g) fun r e' => List.Forall₂ (R · · e'.book) l r := by
  induction l generalizing e with
  | nil => exact .pure fun _ _ => .nil
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h e le_rfl x (by simp)).bind fun a e₁ l₁ r => (ih fun e' l' y m => h e' (l₁.trans l') y (by simp [m])).bind fun _ e₂ l₂ r' => .pure fun e₃ l₃ =>
      .cons (up _ _ _ _ (l₂.trans l₃) r) (r'.imp fun _ _ => up _ _ _ _ l₃)
omit [Easy S] in
theorem Tries.gives {c : Code F Unit} {A : Book F → Prop} (h : X.Gives S u c () A) : X.Tries S u c A := fun w g => by
  obtain ⟨w', gr, m⟩ := h w g
  revert m; rcases (X.run c u).1 with _ | _ <;> intro m
  exacts [m.elim, ⟨⟨gr, w', ⟨g, w'.fit⟩, m.1⟩, m.2.2⟩]
omit [Easy S] in
/-- The place is a member and its request waits in both states, or the act is refused at once in both. -/
theorem file_cases (h : X.Base C k u s s' tr) (p n) : (∃ K j G G' q z q', member (F := F) s p = Bytes.need (some (K, j, G)) ∧ (s.place p).asked n = some (q, z) ∧
      (∀ t, val t (s'.member X.G.D p) = some (X.G.com K, j, G')) ∧ X.Waits u.book s s' p n K j q z q') ∨
    ((member (F := F) s p = failure ∧ ∀ t, val t (s'.member X.G.D p) = none) ∨ ∃ y, member (F := F) s p = Bytes.need (some y) ∧ (s.place p).asked n = none ∧
      (s'.place p).asked n = none) := by
  obtain ⟨o, e, -⟩ := member_eq (F := F) s p
  have all (t) : val t (s'.member X.G.D p) = val X.t (s'.member X.G.D p) := (veil_member_val ..).symm.trans (veil_member_val ..)
  have m := (member_sim (S := fun _ => False) h.rel h.wf (by rw [e]; exact h.good)).2.2
  rw [e] at m ⊢
  simp only [all]
  generalize val X.t (s'.member X.G.D p) = o' at m
  rcases o with _ | ⟨K, j, G⟩ <;> rcases o' with _ | ⟨K', j', G'⟩
  · exact .inr (.inl ⟨rfl, fun _ => rfl⟩)
  · exact m.elim
  · exact m.elim
  obtain ⟨-, (rfl : K' = _), (rfl : j' = j), sits, -⟩ := m
  have w := waits (n := n) h sits
  generalize (s.place p).asked n = x, (s'.place p).asked n = x' at w
  cases w with
  | none => exact .inr (.inr ⟨_, rfl, rfl, rfl⟩)
  | some w => exact .inl ⟨_, _, _, _, _, _, _, rfl, rfl, fun _ => rfl, w.2⟩
end Case

end KeyMoves.Bytes
