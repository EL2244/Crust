import MoulinCores.Witness.Engine.Signs.FirstPlan
import MoulinCores.Witness.Engine.First.Honest.BatchesMoves

/-! # Moves of batches in the first kind, from those of the second, behind any ports -/
noncomputable section
namespace MoulinCores.Run.Signs.First
open Common Common.KeyOnly Finset Function Classical SeedEngine Run.First
open SeedEngine.Setting hiding w B A E K F top deep star θ
open Run.Honest (Meet order plainOn plainOn_bind plainOn_map plainOn_port)
open Run.First.Honest.Batches (spare join_facts)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {c : p.Crew} {ν : Vec 5 Short → PMF Pair} {N : Counts}
  {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {key : Key} {α γ Q Z β σ : Type} {A : Q → Type} {Y : Z → Type}
  {E : Ports F ∅ C' Q A Z β Y} {h : (z : Q) → σ → PMF (A z × σ)} {s : Home F ∅ C'} {u : σ}

variable (ν N H E h key) in
/-- The host of the second kind. -/
abbrev base := stepWith ν N H (spare F) E.toPorts h key
/-- Code of the second kind, as code of the first. -/
def conv (x : F.Code Q A α) : Run.First.Code F Q A α := x.via fun | .inl z => outer z | .inr z => sample z.law
theorem plain_bind (m : Run.First.Code F Q A α) (k : α → Run.First.Code F Q A γ) : plain H T (m >>= k) = plain H T m >>= fun a => plain H T (k a) := via_bind ..
theorem plain_map (m : Run.First.Code F Q A α) (k : α → γ) : plain H T (k <$> m) = k <$> plain H T m := via_map ..
theorem plain_port (m : Prog Q A α) : plain H T (port m) = m := by
  rw [plain, port, via_via]; simp only [outer, via_call]; exact via_self m
variable (H T) in
/-- The code reads alike in both games. -/
def Alike (x : F.Code Q A α) : Prop := plain H T (conv x) = plainOn H (spare F) x
theorem Alike.port (m : Prog Q A α) : Alike H T (Frame.port m : F.Code Q A α) := by
  have : conv (Frame.port m : F.Code Q A α) = Run.First.port m := by simp only [conv, Frame.port, Run.First.port, via_via, via_call]
  rw [Alike, plainOn_port, this, plain_port]
theorem Alike.pure (a : α) : Alike H T (pure a : F.Code Q A α) := rfl
theorem Alike.sample (l : PMF α) : Alike H T (sample l : F.Code Q A α) := rfl
theorem Alike.bind {m : F.Code Q A α} {k : α → F.Code Q A γ} (a : Alike H T m) (b : ∀ a, Alike H T (k a)) : Alike H T (m >>= k) := by
  rw [Alike, plainOn_bind, conv, via_bind, plain_bind]
  exact congrArg₂ _ a (funext b)
theorem Alike.map {m : F.Code Q A α} (k : α → γ) (a : Alike H T m) : Alike H T (k <$> m) := by
  rw [map_eq_pure_bind]; exact a.bind fun _ => .pure _
theorem Alike.forM {ι : Type} {k : ι → F.Code Q A Unit} (a : ∀ i, Alike H T (k i)) (l : List ι) : Alike H T (l.forM k) := by
  induction l with
  | nil => exact .pure _
  | cons i l ih => exact (a i).bind fun _ => ih
/-- The moves that both games share. -/
def Shared : F.Turn Z → Prop | .hash _ | .late .. => False | _ => True
theorem alike_turn {x} (hx : Shared x) (b : F.Home ∅ C') : Alike H T (Frame.turnWith ν N E.toPorts key x b) := by
  rcases x with _ | _ | j | ⟨j, o | x⟩ | ⟨j, m⟩ | _ | _ | z <;> simp only [Frame.turnWith, Frame.turn]
  · exact hx.elim
  · split_ifs
    exacts [.pure _, (Alike.forM (fun _ => .port _) _).bind fun _ => .pure _, .pure _, (Alike.forM (fun _ => .port _) _).bind fun _ => .pure _, .pure _]
  · split_ifs
    exacts [.pure _, (Alike.port _).map _]
  · split_ifs
    · split
      · exact .pure _
      · exact (Alike.sample _).bind fun _ => (Alike.port _).bind fun r => by cases r <;> exact .pure _
    · exact (Alike.port _).map _
  · exact (Alike.port _).map _
  · split
    · split_ifs
      exacts [(Alike.port _).bind fun r => by cases r <;> exact .pure _, .pure _]
    · exact .pure _
  · exact .pure _
  · exact hx.elim
  · exact (Alike.port _).map _
theorem law_common {x} (hx : Shared x) : lawWith h (plain H T (common N ν E key x s)) u =
    (base ν N H key E h (.inr x) (s.base, u)).map fun r => ((r.1, { s with base := r.2.1 }), r.2.2) := by
  have e' : common N ν E key x s = (fun r => (r.1, { s with base := r.2 })) <$> conv (Frame.turnWith ν N E.toPorts key x s.base) := by
    rw [common, conv]; congr 2
  rw [e', plain_map, show plain H T (conv _) = _ from alike_turn hx _, lawWith_map]
  exact Eq.symm ((PMF.map_comp ..).trans rfl)
theorem step_turn (x) : step panel ν N H T E h key (.inr x) (s, u) =
    (lawWith h (plain H T (turn panel N ν E key x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl

/-! ## Single moves -/
theorem step_draw (j) : step panel ν N H T E h key (.inr (.draw j)) (s, u) =
    (base ν N H key E h (.inr (.draw j)) (s.base, u)).map fun r => (r.1, { s with base := r.2.1 }, r.2.2) := by
  rw [step_turn, turn, law_common (by trivial), PMF.map_comp]; rfl
theorem step_engine (z) : step panel ν N H T E h key (.inr (.engine z)) (s, u) =
    (base ν N H key E h (.inr (.engine z)) (s.base, u)).map fun r => (r.1, { s with base := r.2.1 }, r.2.2) := by
  rw [step_turn, turn, law_common (by trivial), PMF.map_comp]; rfl
theorem step_start {j} {o : F.Order} (hp : Pooled s.base.toFront j o) : step panel ν N H T E h key (.inr (.start j (.inl o))) (s, u) =
    (base ν N H key E h (.inr (.start j (.inl o))) (s.base, u)).map fun r => (r.1,
      { s with base := r.2.1, more := if Option.isSome r.1 then s.more.start s.base.toFront j (.inl o) else s.more }, r.2.2) := by
  rw [step_turn, turn, if_pos (by rintro _ ⟨⟩; exact hp), plain_map, lawWith_map, law_common (by trivial), PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [comp_apply]
  split_ifs <;> rfl
theorem step_collect {j m named} (hh : s.more.helping s.base.toFront j m = none) : step panel ν N H T E h key (.inr (.collect j m named)) (s, u) =
    (base ν N H key E h (.inr (.collect j m)) (s.base, u)).map fun r => (r.1,
      { s with base := r.2.1, more := if r.1 then (s.base.runs j m).elim s.more (s.more.name · named) else s.more }, r.2.2) := by
  rw [step_turn, turn]
  simp only [hh]
  rw [plain_map, lawWith_map, law_common (by trivial), PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [comp_apply]
  split_ifs <;> rfl
theorem step_help {j m n named out} (hh : s.more.helping s.base.toFront j m = some n) (h' : lawWith h (E.result j m) u = .pure (some out, u)) :
    step panel ν N H T E h key (.inr (.collect j m named)) (s, u) = .pure (True, { s with
      helped := update s.helped j (update (s.helped j) n (some out)), more := { s.more with taken := insert (j, n) s.more.taken } }, u) := by
  rw [step_turn, turn]
  simp only [hh, plain_bind, plain_port]
  rw [lawWith_seq, h', PMF.pure_bind]
  exact PMF.pure_map ..

/-! ## What the moves of the second kind change -/
variable {b : F.Home ∅ C'} {j : p.Party} {o : F.Order}
theorem base_turn (x) : base ν N H key E h (.inr x) (b, u) =
    (lawWith h (plainOn H (spare F) (Frame.turnWith ν N E.toPorts key x b)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem base_start {r} (hr : r ∈ (base ν N H key E h (.inr (.start j (.inl o))) (b, u)).support) :
    (r.2.1.toFront = b.toFront ∨ j ∈ p.signers o.crew ∧ b.join N ∅ j o = some r.2.1.toFront) ∧
    ((j ∈ p.signers o.crew ∧ r.2.2 = u) ∨ ∃ w, (r.1, r.2.2) ∈ (lawWith h (E.start j (.inl o) w) u).support) := by
  rw [base_turn, Frame.turnWith] at hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  split_ifs at hv with sg
  · split at hv
    · rw [mem_lawWith_pure.1 hv]; exact ⟨.inl rfl, .inl ⟨sg, rfl⟩⟩
    next s' js =>
    simp only [plainOn_bind, plainOn_port] at hv
    rw [show plainOn H _ (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.mem_support_bind_iff] at hv
    obtain ⟨y, -, hv⟩ := hv
    obtain ⟨⟨_ | a, v'⟩, ha, hv⟩ := mem_lawWith_seq.1 hv <;> rw [mem_lawWith_pure.1 hv]
    exacts [⟨.inl rfl, .inr ⟨_, ha⟩⟩, ⟨.inr ⟨sg, js⟩, .inr ⟨_, ha⟩⟩]
  · rw [plainOn_map, plainOn_port] at hv
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hv
    exact ⟨.inl rfl, .inr ⟨_, ha⟩⟩
theorem base_draw {r} (hr : r ∈ (base ν N H key E h (.inr (.draw j)) (b, u)).support) : r.2.1.desk = b.desk := by
  rw [base_turn, Frame.turnWith, Frame.turn] at hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  split_ifs at hv
  · rw [mem_lawWith_pure.1 hv]
  · rw [plainOn_map] at hv
    obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hv
    dsimp only; split_ifs <;> rfl
  all_goals nofun
theorem base_engine {z r} (hr : r ∈ (base ν N H key E h (.inr (.engine z)) (b, u)).support) : r.2.1 = b := by
  rw [base_turn, Frame.turnWith, Frame.turn, plainOn_map] at hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hv
  rfl
  all_goals nofun
theorem base_collect {m o u'} (e : lawWith h (E.result j m) u = .pure (o, u)) (e' : lawWith h (E.result j m) u' = .pure (o, u')) : ∃ (y : Prop) (b' : F.Home ∅ C'),
    base ν N H key E h (.inr (.collect j m)) (b, u) = .pure (y, b', u) ∧ base ν N H key E h (.inr (.collect j m)) (b, u') = .pure (y, b', u') ∧
    ((¬ y ∧ b' = b) ∨ y ∧ (b'.runs = b.runs ∧ b'.orders = b.orders) ∧ ∃ n, b.runs j m = some n ∧
      b'.desk.book.status = update b.desk.book.status j (update (b.desk.book.status j) n .passed)) := by
  rw [base_turn, base_turn, Frame.turnWith, Frame.turn]
  · split
    · next n q z =>
      split_ifs
      · rw [plainOn_bind, plainOn_port, lawWith_seq, lawWith_seq, e, e', PMF.pure_bind, PMF.pure_bind]
        cases o
        · exact ⟨False, b, PMF.pure_map .., PMF.pure_map .., .inl ⟨id, rfl⟩⟩
        · obtain ⟨n', e₁, e₂⟩ := Option.bind_eq_some_iff.1 z
          obtain ⟨_, -, e₂⟩ := Option.map_eq_some_iff.1 e₂
          cases e₂
          exact ⟨True, _, PMF.pure_map .., PMF.pure_map .., .inr ⟨trivial, ⟨rfl, rfl⟩, _, e₁, rfl⟩⟩
      · exact ⟨False, b, PMF.pure_map .., PMF.pure_map .., .inl ⟨id, rfl⟩⟩
    · exact ⟨False, b, PMF.pure_map .., PMF.pure_map .., .inl ⟨id, rfl⟩⟩
  all_goals nofun

/-! ## Runs that follow a run of the second kind -/
section Follows
variable {M : Type} (G : (x : Bytes ⊕ F.Turn Z) → F.Home ∅ C' × σ → PMF (Two (fun _ => Out) (Frame.Turn.Reply β Y) x × F.Home ∅ C' × σ))
  (S : (x : Bytes ⊕ Turn F Z) → M × σ → PMF (Two (fun _ => Out) (Turn.Reply β Y) x × M × σ)) (get : M → Home F ∅ C')
/-- Each path of the program beside `G` is a path of its lift beside `S`. The relations read the state behind the ports in both runs. -/
def Follows (I J : σ → M → σ → Prop) (q : F.Player Z β Y α) : Prop := ∀ m u u', I u m u' → ∀ r ∈ (lawWith G q ((get m).base, u)).support,
  ∃ m' v, J r.2.2 m' v ∧ (get m').base = r.2.1 ∧ (r.1, m', v) ∈ (lawWith S (q.via (lift β Y)) (m, u')).support
variable {G S get} {I J L : σ → M → σ → Prop}
theorem Follows.pure (a : α) : Follows G S get I I (pure a) := fun m u u' i r hr => by
  rw [mem_lawWith_pure.1 hr]; exact ⟨m, u', i, rfl, mem_lawWith_pure.2 rfl⟩
theorem Follows.bind {q : F.Player Z β Y α} {k : α → F.Player Z β Y γ} (a : Follows G S get I J q) (b : ∀ x, Follows G S get J L (k x)) :
    Follows G S get I L (q >>= k) := fun m u u' i r hr => by
  obtain ⟨⟨y, s₁, u₁⟩, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨m₁, v₁, j₁, e, mem⟩ := a m u u' i _ hy
  dsimp only at e j₁ mem hr
  subst e
  obtain ⟨m₂, v₂, j₂, e₂, mem₂⟩ := b y m₁ u₁ v₁ j₁ r hr
  exact ⟨m₂, v₂, j₂, e₂, by rw [via_bind]; exact mem_lawWith_seq.2 ⟨_, mem, mem₂⟩⟩
theorem Follows.map {q : F.Player Z β Y α} (f : α → γ) (a : Follows G S get I J q) : Follows G S get I J (f <$> q) := by
  rw [map_eq_pure_bind]; exact a.bind fun _ => .pure _
theorem Follows.call {x} (a : ∀ m u u', I u m u' → ∀ r ∈ (G x ((get m).base, u)).support,
    ∃ m' v, J r.2.2 m' v ∧ (get m').base = r.2.1 ∧ (r.1, m', v) ∈ (lawWith S (lift β Y x) (m, u')).support) :
    Follows G S get I J (Run.Honest.askOn β Y x) := fun m u u' i r hr => by
  rw [Run.Honest.askOn, lawWith_call] at hr
  rw [Run.Honest.askOn, via_call]; exact a m u u' i r hr
theorem Follows.foldlM {ι : Type} {f : α → ι → F.Player Z β Y α} {R : List ι → σ → M → σ → Prop} (l d : List ι)
    (a : ∀ d' j rest x, d ++ l = d' ++ j :: rest → Follows G S get (R d') (R (d' ++ [j])) (f x j)) (x : α) :
    Follows G S get (R d) (R (d ++ l)) (l.foldlM f x) := by
  induction l generalizing d x with
  | nil => rw [List.append_nil]; exact .pure _
  | cons j l ih =>
    rw [List.foldlM_cons, List.append_cons]
    exact (a d j l x rfl).bind fun y => ih (d ++ [j]) (fun d' i rest x e => a d' i rest x (by rw [← e]; simp)) y
theorem Follows.via {Q' : Type} {A' : Q' → Type} {k : (z : Q') → F.Player Z β Y (A' z)} (a : ∀ z, Follows G S get I I (k z)) (q : Prog Q' A' α) :
    Follows G S get I I (q.via k) := by
  induction q using Prog.induction_do with
  | hp x => exact .pure x
  | hs δ l f ih =>
    intro m u u' i r hr
    rw [via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨m', v, x₁, x₂, x₃⟩ := ih y m u u' i r hr
    exact ⟨m', v, x₁, x₂, by rw [via_bind, via_sample, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]; exact ⟨y, hy, x₃⟩⟩
  | hc z f ih => rw [via_bind, via_call]; exact (a z).bind ih
theorem Follows.meet {q : F.Player Z β Y α} (a : Follows G S get I J q) {m u u' Φ} (i : I u m u') (b : Meet false (lawWith G q ((get m).base, u)) Φ) :
    Meet false (lawWith S (q.via (lift β Y)) (m, u')) fun r => ∃ v, Φ (r.1, (get r.2.1).base, v) ∧ J v r.2.1 r.2.2 := by
  obtain ⟨r, hr, e⟩ := b
  obtain ⟨m', v, x₁, x₂, x₃⟩ := a m u u' i r hr
  exact ⟨_, x₃, r.2.2, x₂ ▸ e, x₁⟩
end Follows

end MoulinCores.Run.Signs.First
