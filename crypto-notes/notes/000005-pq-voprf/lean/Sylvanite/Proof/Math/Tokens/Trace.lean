import Sylvanite.Proof.Math.Tokens.TraceStep
/-!
Proofs of the statements `OneTry`, `UrlOk`, `SealOk`, `Silent` and `OncePerPeriod` of System.lean for one client
object, under any events.
-/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type} {c : Config L} {o : Obj L N A W} {m : Memory}

/-- The state in which each kind of action is under way. -/
def At.Does : At L N A → Action N A W → Prop
  | pos, .blind .. => ∃ p e ns r, pos = .blind p e ns r
  | pos, .post .. => ∃ p e ns, pos = .post p e ns
  | pos, .finalize _ => ∃ p e ns as r i, pos = .finalize p e ns as r i
  | pos, .get .. => ∃ p e x, pos = .keyGet p e x
  | pos, .load .. => ∃ p e x, pos = .keyOld p e x
  | pos, .seal _ => ∃ p e x y, pos = .keySeal p e x y
  | pos, .check .. => ∃ p e x, pos = .keyCheck p e x
  | pos, .header _ => pos = .idle
  | _, _ => True

theorem Inv.does {pos a} (h : Inv c o m pos a) : pos.Does a := by
  cases pos <;> simp only [Inv] at h
  case idle => cases a <;> simp_all [At.Does, Action.ends]
  case keyOld => obtain ⟨-, -, -, rfl | ⟨rfl, -⟩⟩ := h <;> simp [At.Does]
  case takeSwap => obtain ⟨-, -, -, _, _, _, -, -, rfl⟩ := h; trivial
  case beginSwap => obtain ⟨-, -, -, _, _, -, -, rfl⟩ := h; trivial
  all_goals first
    | (obtain ⟨rfl, -⟩ := h; simp [At.Does])
    | (obtain ⟨⟨_, rfl⟩, -⟩ := h; simp [At.Does])
    | (obtain ⟨⟨_, _, rfl⟩, -⟩ := h; simp [At.Does])

theorem Inv.noFail {pos a} (h : Inv c o m pos a) (hf : ¬ NoFail c o) : ∃ e, a = .fail e := by
  cases pos <;> simp only [Inv, GoalOk] at h
  case idle => exact h.2.1 hf
  all_goals exact absurd (Quiet.noFail (by tauto)) hf

theorem Obj.Reach.at (h : o.Reach c) {a} (ha : o.act = a) : Inv c o o.mem o.pos a ∧ o.pos.Does a :=
  ha ▸ ⟨h.good.2, h.good.2.does⟩

theorem one_le_count (h : 1 ≤ c.batch) : max 1 c.count = c.count := by
  unfold Config.count; split <;> omega

variable (L N A W)

theorem allParts_ok {l r} (h : allParts l = .ok r) : none ∉ l ∧ r.length = l.length := by
  induction l generalizing r with
  | nil => cases h; simp
  | cons x xs ih =>
    cases x with
    | none => cases h
    | some x =>
      cases hx : allParts xs <;> simp [allParts, hx, Except.map] at h
      subst h; simpa using ih hx

theorem responses_ok {c : Config L} {ev : Event N A W} {r} (h : responses c ev = .ok r) :
    ∃ media b, ev = .reply 200 media b ∧ (c.count ≤ 1 → r.length = 1) ∧
      (1 < c.count → ∃ parts, L.split b c.kind c.count = .ok parts ∧ none ∉ parts ∧ r.length = parts.length) := by
  cases ev <;> simp only [responses, reduceCtorEq] at h
  rename_i s media b
  split_ifs at h with h1 h2 h3
  · refine ⟨media, b, by rw [not_not.1 h1], by omega, fun _ => ?_⟩
    cases hs : L.split b c.kind c.count <;> rw [hs] at h
    · cases h
    · exact ⟨_, rfl, allParts_ok h⟩
  · cases h; exact ⟨media, b, by rw [not_not.1 h1], fun _ => rfl, fun x => absurd x h3⟩

theorem oneTry : OneTry L N A W := by
  intro c hb hs o h
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_, fun hf => h.good.2.noFail (not_not.2 hf)⟩ <;>
    cases hx : o.act <;> simp only [hx, Action.isPost, Action.isBlind, Action.isFinalize, reduceCtorEq] at ha
  · obtain ⟨hi, p, e, ns, hp⟩ := h.at hx
    rw [hp] at hi; exact hi.2.2.2.1
  · obtain ⟨hi, p, e, ns, r, hp⟩ := h.at hx
    rw [hp] at hi; exact hi.2.2.2.1
  · obtain ⟨hi, p, e, ns, as, r, i, hp⟩ := h.at hx
    rw [hp] at hi
    obtain ⟨-, -, -, -, h1, h2, h3, _, _, _, _, ev, -, hr⟩ := hi
    obtain ⟨_, b, -, a1, a2⟩ := responses_ok L N A W hr
    change fins o.cur < blinds o.cur
    rw [h1, h2]
    by_cases hc : 1 < c.count
    · obtain ⟨parts, b1, -, b2⟩ := a2 hc
      have := hs _ _ _ _ b1; omega
    · have := a1 (by omega); omega

theorem requestUrl_ok {c : Config L} {uri u} (h : requestUrl c uri = .ok u) :
    if c.requestUrl ≠ [] then u = c.requestUrl else c.base ++ [47] <+: u := by
  unfold requestUrl at h
  split_ifs at h ⊢ with h1 h2 h3 h4 h5 h6 <;> cases h
  · rfl
  · exact h3
  · exact (List.prefix_append_right_inj _).2 h5
  · rw [List.append_assoc]
    exact (List.prefix_append_right_inj _).2 (List.IsPrefix.trans (by decide) (List.prefix_append _ _))

theorem urlOk : UrlOk L N A W := by
  intro c o h
  refine ⟨fun u f b l ha => ?_, fun u l ha => ?_⟩
  · obtain ⟨hi, p, e, ns, hp⟩ := h.at ha
    rw [hp] at hi
    obtain ⟨⟨_, _, h1⟩, ⟨⟨-, -, d, -, -, hu, -⟩, -⟩, -⟩ := hi
    cases h1; exact requestUrl_ok L hu
  · obtain ⟨hi, p, e, x, hp⟩ := h.at ha
    rw [hp] at hi
    obtain ⟨h1, ⟨⟨-, -, d, hu, hkey, -⟩, he, -⟩, -⟩ := hi
    cases h1; exact ⟨d, e, hu, hkey.2 _ he, rfl⟩

theorem sealOk : SealOk L N A W := by
  intro c o h
  refine ⟨fun t ha => ?_, fun k s ha => ?_⟩
  · obtain ⟨hi, p, e, x, y, hp⟩ := h.at ha
    rw [hp] at hi
    obtain ⟨h1, ⟨⟨⟨-, -, d, -, hkey, -⟩, he, -⟩, -⟩, -, pk, h2⟩ := hi
    cases h1; exact ⟨e, pk, y, rfl, h2, d, hkey.2 _ he⟩
  · obtain ⟨hi, p, e, x, hp⟩ := h.at ha
    rw [hp] at hi
    obtain ⟨⟨⟨-, -, d, -, hkey, -⟩, he, -⟩, -, -, h1 | ⟨h1, a, b⟩⟩ := hi <;> cases h1
    exact ⟨a, e, _, d, rfl, hkey.2 _ he, b⟩

theorem silent : Silent L N A W := by
  intro c o h
  have g := h.good.2
  dsimp only at g
  generalize o.pos = pos at g
  generalize o.act = a at g
  have k : ∀ {p e}, KeyOk c o p e → o.op = 1 := fun x => x.2.2.1.1
  cases pos <;> simp only [Inv, GoalOk, EndOk, Held] at g
  case idle => exact ⟨fun _ => .inr g.1, fun _ x => by cases a <;> first | (cases x; done) | cases g.1⟩
  case takeRead => obtain ⟨rfl, -, e, -⟩ := g; exact ⟨fun _ => .inl rfl, fun x => by omega⟩
  case takeSwap => obtain ⟨-, e, -, _, _, _, -, -, rfl⟩ := g; exact ⟨fun _ => .inl rfl, fun x => by omega⟩
  case forgetRead => obtain ⟨rfl, -, e⟩ := g; exact ⟨fun _ => .inl rfl, fun x => by omega⟩
  case forgetSwap => obtain ⟨⟨_, _, rfl⟩, -, e⟩ := g; exact ⟨fun _ => .inl rfl, fun x => by omega⟩
  case addRead | addSwap => exact ⟨fun x => absurd g.2.2.1.1 x, fun _ _ => g.2.2.1.2⟩
  case keyOld => obtain ⟨q, -, -, rfl | ⟨rfl, -⟩⟩ := g <;> exact ⟨fun x => absurd (k q) x, fun _ => nofun⟩
  case beginSwap => obtain ⟨-, q, -, _, _, -, -, rfl⟩ := g; exact ⟨fun x => absurd q x, fun _ => nofun⟩
  case keyRead | keyCheck | keyGet | keyNew => obtain ⟨rfl, q, -⟩ := g; exact ⟨fun x => absurd (k q) x, fun _ => nofun⟩
  case keySeal | beginRead | nonces | blind => obtain ⟨rfl, q, -⟩ := g; exact ⟨fun x => absurd (k q.1) x, fun _ => nofun⟩
  case keySwap => obtain ⟨⟨_, _, rfl⟩, q, -⟩ := g; exact ⟨fun x => absurd (k q.1) x, fun _ => nofun⟩
  case post => obtain ⟨⟨_, _, rfl⟩, q, -⟩ := g; exact ⟨fun x => absurd (k q) x, fun _ => nofun⟩
  case finalize => obtain ⟨⟨_, rfl⟩, q, -⟩ := g; exact ⟨fun x => absurd (k q) x, fun _ => nofun⟩
  case dueRead => obtain ⟨rfl, -, q, -⟩ := g; exact ⟨fun x => absurd q x, fun _ => nofun⟩
  case list => obtain ⟨rfl, ⟨-, q, -⟩, -⟩ := g; exact ⟨fun x => absurd q x, fun _ => nofun⟩
  case dueSwap => obtain ⟨⟨_, _, rfl⟩, ⟨-, q, -⟩, -⟩ := g; exact ⟨fun x => absurd q x, fun _ => nofun⟩
  case refundRead => obtain ⟨rfl, q, -⟩ := g; exact ⟨fun x => absurd q.1 x, fun _ => nofun⟩
  case refundSwap => obtain ⟨⟨_, _, rfl⟩, q, -⟩ := g; exact ⟨fun x => absurd q.1 x, fun _ => nofun⟩

theorem oncePerPeriod : OncePerPeriod L N A W := by
  intro c o h ha
  have k : ∀ {p e}, KeyOk c o p e → o.op = 1 ∧ ∃ i, o.Noted c i := fun x => ⟨x.2.2.1.1, _, x.2.2.1.2⟩
  cases hx : o.act <;> simp only [hx, Action.isPost, Action.isBlind, reduceCtorEq, exists_false, or_self, Bool.false_eq_true] at ha
  · obtain ⟨hi, p, e, x, hp⟩ := h.at hx
    rw [hp] at hi; exact k hi.2.1
  · obtain ⟨hi, p, e, x, hp⟩ := h.at hx
    rw [hp] at hi; exact k hi.2.1
  · obtain ⟨hi, p, e, x, r, hp⟩ := h.at hx
    rw [hp] at hi; exact k hi.2.1.1

end Sylvanite.Tok.Client
