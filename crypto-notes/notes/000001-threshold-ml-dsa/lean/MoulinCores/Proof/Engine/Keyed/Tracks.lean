import MoulinCores.Statement.Engine.Keyed
import MoulinCores.Proof.Engine.Keyed.Func
import MoulinCores.Proof.Engine.Specified.Stack
import MoulinCores.Proof.Engine.First.Owned

/-! # The notes of the adversary of the functionality follow the memory of the signers -/
noncomputable section
namespace MoulinCores.Run.Follow
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open Run.Frame Frame.Supply Enters Stack
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C')

/-- The functionality, with each entry handed in at its call. -/
abbrev entered (c : (F.setting C C').Both) (u : (func X.profile X.matching).σ) := lawWith (func X.profile X.matching).answer (passing (fun _ => ()) c) u
/-- The part of the notes that follows runs, with the requests `b` of starts. -/
def seen (t : F.Track C C') (b : p.Party → ℕ → Option (F.Order ⊕ Bytes)) : Seen (F.setting C C') := ⟨t.open, t.judged, b, t.salts⟩
/-- The public memory `s` and the results `res` of passes, against the notes and the functionality. -/
structure Tied (s : F.Front) (res : p.Party → ℕ → Option (F.setting C C').Result) (t : F.Track C C') (u : (func X.profile X.matching).σ)
    (b : p.Party → ℕ → Option (F.Order ⊕ Bytes)) : Prop where
  sound : Sound u (seen t b)
  (orders : t.orders = s.orders) (salts : t.salts = s.salts) (runs : t.runs = s.runs) (batch : t.batch = s.batch)
  requests : t.desk.book.requests = s.desk.book.requests
  nodup : s.orders.Nodup
  length : s.desk.book.requests.length = s.orders.length
  crew : ∀ (n : ℕ) o, s.orders[n]? = some o → ∃ r, s.desk.book.requests[n]? = some r ∧ r.crew = o.crew
  began : ∀ j m n, s.runs j m = some n → ∃ o, s.orders[n]? = some o ∧ b j m = some (.inl o)
  results : ∀ j n out, res j n = some out → ∃ o, s.orders[n]? = some o ∧ Dug u.1 (.inl o) out.digest
  digest : ∀ j n, t.digest j n = (res j n).map (·.digest)

variable {X} {s s' : F.Front} {res} {t : F.Track C C'} {u u' : (func X.profile X.matching).σ} {b}
theorem tied_start (hu : u ∈ (func X.profile X.matching).start.support) : Tied X {} (fun _ _ => none) {} u fun _ _ => none :=
  ⟨sound_start hu, rfl, rfl, rfl, rfl, rfl, .nil, rfl, by simp, nofun, nofun, fun _ _ => rfl⟩
/-- **Parties that have passed one batch hold one last digest.** -/
theorem Tied.agree (h : Tied X s res t u b) {j j' n o o'} (e : res j n = some o) (e' : res j' n = some o') : o.digest = o'.digest := by
  obtain ⟨x, a, d⟩ := h.results _ _ _ e
  obtain ⟨x', a', d'⟩ := h.results _ _ _ e'
  cases a.symm.trans a'
  exact h.sound.same d d'
/-- **Two batches have two last digests.** -/
theorem Tied.apart (h : Tied X s res t u b) {j j' n n' o o'} (e : res j n = some o) (e' : res j' n' = some o') (z : o.digest = o'.digest) : n = n' := by
  obtain ⟨x, a, d⟩ := h.results _ _ _ e
  obtain ⟨x', a', d'⟩ := h.results _ _ _ e'
  cases h.sound.apart d (z ▸ d')
  obtain ⟨l, a⟩ := List.getElem?_eq_some_iff.1 a
  obtain ⟨l', a'⟩ := List.getElem?_eq_some_iff.1 a'
  exact (List.Nodup.getElem_inj_iff h.nodup).1 (a.trans a'.symm)
/-- A change of other parts of the public memory. -/
theorem Tied.same (h : Tied X s res t u b) (e₁ : s'.orders = s.orders) (e₂ : s'.salts = s.salts) (e₃ : s'.runs = s.runs) (e₄ : s'.batch = s.batch)
    (e₅ : s'.desk.book.requests = s.desk.book.requests) : Tied X s' res t u b :=
  ⟨h.sound, h.orders.trans e₁.symm, h.salts.trans e₂.symm, h.runs.trans e₃.symm, h.batch.trans e₄.symm, h.requests.trans e₅.symm, e₁ ▸ h.nodup,
    e₁ ▸ e₅ ▸ h.length, e₁ ▸ e₅ ▸ h.crew, e₁ ▸ e₃ ▸ h.began, e₁ ▸ h.results, h.digest⟩
/-- The notes `t'` differ in what follows runs and in the named streams alone. -/
structure Alike (t t' : F.Track C C') : Prop where (front : t'.toFront = t.toFront) (digest : t'.digest = t.digest) (name : t'.name = t.name)
theorem Tied.move (h : Tied X s res t u b) {t'} (a : Alike t t') (z : Sound u' (seen t' b)) (d : ∀ x g, Dug u.1 x g → Dug u'.1 x g) : Tied X s res t' u' b :=
  ⟨z, a.front ▸ h.orders, a.front ▸ h.salts, a.front ▸ h.runs, a.front ▸ h.batch, a.front ▸ h.requests, h.nodup, h.length, h.crew, h.began,
    fun j n o e => let ⟨x, y, z⟩ := h.results j n o e; ⟨x, y, d _ _ z⟩, a.digest ▸ h.digest⟩
/-- The call is neither a draw nor a start. -/
def Plain : (F.setting C C').Both → Prop | .inl (.draw _) | .inl (.start ..) => False | _ => True
theorem see_plain {c} (hc : Plain c) (t : F.Track C C') (a) : Alike t (t.see c a) ∧ ∀ b, seen (t.see c a) b = (seen t b).see c a := by
  rcases c with (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | ⟨j, m, o⟩) <;> first | exact hc.elim | exact ⟨⟨rfl, rfl, rfl⟩, fun _ => rfl⟩ | skip
  by_cases z : (j, m) ∈ t.open <;> simp only [Track.see, Seen.see, seen, z, if_true, if_false] <;> exact ⟨⟨rfl, rfl, rfl⟩, fun _ => by first | rfl | trivial⟩
theorem Tied.plain (h : Tied X s res t u b) {c r} (hc : Plain c) (hr : r ∈ ((func X.profile X.matching).answer c u).support) :
    Tied X s res (t.see c r.1) r.2 b :=
  have k := h.sound.step hr
  h.move (see_plain hc t _).1 ((see_plain hc t _).2 b ▸ k.sound) k.dug
theorem entered_call {c : (F.setting C C').Both} (hc : ∀ j n e o, c ≠ .inr (.enter j n e o)) (u) :
    entered X c u = (func X.profile X.matching).answer c u := by
  have : passing (fun _ => ()) c = call c := by
    rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd rfl (hc _ _ _ _)
  rw [entered, this, lawWith_call]
theorem Tied.entered (h : Tied X s res t u b) {c r} (hc : Plain c) (hr : r ∈ (entered X c u).support) : Tied X s res (t.see c r.1) r.2 b := by
  by_cases e : ∃ j n e o, c = .inr (.enter j n e o)
  · obtain ⟨j, n, e, o, rfl⟩ := e
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at hx hr
    exact (h.plain (c := .inl (.give j n fun _ => ())) trivial hx).plain hc hr
  · exact h.plain hc (entered_call (fun j n x o z => e ⟨j, n, x, o, z⟩) u ▸ hr)
/-- A draw. -/
theorem Tied.draw (h : Tied X s res t u b) {j r} (hr : r ∈ (Follow.entered X (.inl (.draw j)) u).support) :
    Tied X (if Option.isSome r.1 then { s with salts := update s.salts j (s.salts j + 1) } else s) res (t.see (.inl (.draw j)) r.1) r.2 b := by
  rw [entered_call (by rintro _ _ _ _ ⟨⟩)] at hr
  have k := h.sound.step hr
  obtain ⟨_ | a, u'⟩ := r
  · exact h.move ⟨rfl, rfl, rfl⟩ k.sound k.dug
  · exact ⟨k.sound, h.orders, by show update t.salts j (t.salts j + 1) = _; rw [h.salts]; rfl, h.runs, h.batch, h.requests, h.nodup, h.length, h.crew, h.began,
      fun j n o e => let ⟨x, y, z⟩ := h.results j n o e; ⟨x, y, k.dug _ _ z⟩, h.digest⟩
/-- A start that is refused. -/
theorem Tied.refused (h : Tied X s res t u b) {j x v u'} (hr : (none, u') ∈ (Follow.entered X (.inl (.start j x v)) u).support) : Tied X s res t u' b := by
  rw [entered_call (by rintro _ _ _ _ ⟨⟩)] at hr
  have k := h.sound.step hr
  exact h.move ⟨rfl, rfl, rfl⟩ k.sound k.dug
theorem Tied.began_put (h : Tied X s res t u b) {j m x} (e : b j m = none) {l n k} (z : s.runs l n = some k) :
    ∃ o, s.orders[k]? = some o ∧ put (G := F.setting C C') b j m x l n = some (.inl o) := by
  obtain ⟨o, a, c⟩ := h.began l n k z
  refine ⟨o, a, (put_apply ..).trans ((if_neg ?_).trans c)⟩
  rintro ⟨rfl, rfl⟩
  cases e.symm.trans c
/-- A start of a party that does not sign. It runs under the number of its newest salt. -/
theorem Tied.helps (h : Tied X s res t u b) {j x v v' y u'} (hr : (some y, u') ∈ (Follow.entered X (.inl (.start j x v)) u).support)
    (hj : ∀ o, x = .inl o → j ∉ p.signers o.crew) :
    Tied X s res (t.see (.inl (.start j x v')) (some y)) u' (put (G := F.setting C C') b j y.2 (some x)) ∧ y.2 = s.salts j ∧ b j y.2 = none := by
  rw [entered_call (by rintro _ _ _ _ ⟨⟩)] at hr
  have k := h.sound.step hr
  obtain ⟨e, n⟩ := start_eq h.sound hr rfl
  have : t.see (.inl (.start j x v')) (some y) = { t with «open» := insert (j, y.2) t.open } := by
    rcases x with o | x
    exacts [if_neg (hj o rfl), rfl]
  rw [this]
  exact ⟨⟨k.sound, h.orders, h.salts, h.runs, h.batch, h.requests, h.nodup, h.length, h.crew, fun _ _ _ => h.began_put n,
    fun j n o e => let ⟨x, y, z⟩ := h.results j n o e; ⟨x, y, k.dug _ _ z⟩, h.digest⟩, e.trans (congrFun h.salts j), n⟩
theorem list_orders (s : F.Front) (o : F.Order) : (s.list o).orders[s.number o]? = some o ∧ ∀ (n : ℕ) x, s.orders[n]? = some x → (s.list o).orders[n]? = some x := by
  unfold Front.list Front.number
  by_cases e : o ∈ s.orders
  · rw [if_pos e]; exact ⟨List.getElem?_idxOf e, fun _ _ h => h⟩
  · rw [if_neg e]
    refine ⟨by simp [List.idxOf_eq_length e], fun n x h => ?_⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
theorem join_eq {N : Counts} {j o} (e : s.join N C j o = some s') : s'.orders = (s.list o).orders ∧ s'.salts = s.salts ∧ s'.batch = s.batch ∧
    s'.runs = update s.runs j (update (s.runs j) (s.salts j) (some (s.number o))) ∧ s'.desk.book.requests = (s.list o).desk.book.requests := by
  simp only [Front.join] at e
  split_ifs at e with z
  cases e
  obtain ⟨r, -, -, -, -, e⟩ := Client.local_join _ _ j z.1
  refine ⟨rfl, ?_, ?_, rfl, congrArg (·.requests) e⟩
  · show (s.list o).salts = _; unfold Front.list; split_ifs <;> rfl
  · show (s.list o).batch = _; unfold Front.list; split_ifs <;> rfl
/-- A start of a signer that joins. -/
theorem Tied.join (h : Tied X s res t u b) {N : Counts} {j o v v' y u'} (hr : (some y, u') ∈ (Follow.entered X (.inl (.start j (.inl o) v)) u).support)
    (hj : j ∈ p.signers o.crew) (e : s.join N C j o = some s') :
    Tied X s' res (t.see (.inl (.start j (.inl o) v')) (some y)) u' (put (G := F.setting C C') b j y.2 (some (.inl o))) := by
  rw [entered_call (by rintro _ _ _ _ ⟨⟩)] at hr
  have k := h.sound.step hr
  obtain ⟨salt, n⟩ := start_eq h.sound hr rfl
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := join_eq e
  have num : t.number o = s.number o := by simp only [Front.number, h.orders]
  have req : t.request o = s.request o := by simp only [Front.request, num, h.batch]
  have lists : (t.list o).orders = (s.list o).orders ∧ (t.list o).desk.book.requests = (s.list o).desk.book.requests ∧ (t.list o).salts = t.salts ∧
      (t.list o).batch = t.batch ∧ (s.list o).orders.Nodup ∧ (s.list o).desk.book.requests.length = (s.list o).orders.length ∧
      ∀ (n : ℕ) x, (s.list o).orders[n]? = some x → ∃ r, (s.list o).desk.book.requests[n]? = some r ∧ r.crew = x.crew := by
    unfold Front.list
    rw [h.orders]
    by_cases z : o ∈ s.orders
    · rw [if_pos z, if_pos z]; exact ⟨h.orders, h.requests, rfl, rfl, h.nodup, h.length, h.crew⟩
    rw [if_neg z, if_neg z]
    refine ⟨rfl, by simp only [Front.book, req, h.requests], rfl, rfl, ?_, by simp [Front.book, h.length], fun n x a => ?_⟩
    · exact List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, fun a ha _ hb => by rw [List.mem_singleton.1 hb]; rintro rfl; exact z ha⟩
    · by_cases l : n < s.orders.length
      · obtain ⟨r, c, d⟩ := h.crew n x ((List.getElem?_append_left l).symm.trans a)
        exact ⟨r, (List.getElem?_append_left (h.length ▸ l)).trans c, d⟩
      · have l' := (List.getElem?_eq_some_iff.1 a).1
        obtain rfl : n = s.orders.length := by simp at l'; omega
        obtain rfl : o = x := by simpa using a
        exact ⟨s.request o, by simp [Front.book, ← h.length], rfl⟩
  simp only [Track.see, if_pos hj]
  refine ⟨?_, lists.1.trans e₁.symm, lists.2.2.1.trans (h.salts.trans e₂.symm), ?_, lists.2.2.2.1.trans (h.batch.trans e₃.symm), lists.2.1.trans e₅.symm,
    e₁ ▸ lists.2.2.2.2.1, e₁ ▸ e₅ ▸ lists.2.2.2.2.2.1, e₁ ▸ e₅ ▸ lists.2.2.2.2.2.2, fun l m k z => ?_,
    fun j n o' e => let ⟨x, y, z⟩ := h.results j n o' e; ⟨x, e₁ ▸ (list_orders s o).2 _ _ y, k.dug _ _ z⟩, h.digest⟩
  · exact { k.sound with salts := lists.2.2.1.trans k.sound.salts }
  · show update t.runs j (update (t.runs j) (t.salts j) (some (t.number o))) = _
    rw [e₄, h.runs, h.salts, num]
  · replace salt : y.2 = s.salts j := salt.trans (congrFun h.salts j)
    rw [e₁]
    rw [e₄, ← salt] at z
    replace z : put (G := F.setting C C') s.runs j y.2 (some (s.number o)) l m = some k := z
    rw [put_apply] at z
    split_ifs at z with w
    · cases z; exact ⟨o, (list_orders s o).1, (put_apply ..).trans (if_pos w)⟩
    · obtain ⟨x, a, c⟩ := h.began_put (x := some (.inl o)) n z
      exact ⟨x, (list_orders s o).2 _ _ a, c⟩
/-- A party takes the pass of a run on the request of batch `n`. -/
theorem Tied.take (h : Tied X s res t u b) {j m n o out} (hs : u.1.stand j m = .passed out) (hb : b j m = some (.inl o)) (ho : s.orders[n]? = some o) :
    Tied X s (update res j (update (res j) n (some out))) (t.take j m n) u b := by
  obtain ⟨judged, x, a, d⟩ := h.sound.passed j m out hs
  cases hb.symm.trans a
  have e (l k) : update res j (update (res j) n (some out)) l k = if l = j ∧ k = n then some out else res l k := put_apply (G := F.setting C C') ..
  refine { h with sound := h.sound, results := fun l k o' z => ?_, digest := fun l k => ?_ }
  · rw [e] at z
    split_ifs at z with w
    · cases z; exact ⟨o, w.2 ▸ ho, d⟩
    · exact h.results _ _ _ z
  · rw [e]
    refine (put_apply (G := F.setting C C') t.digest j n (t.judged j m) l k).trans ?_
    split_ifs
    exacts [judged, h.digest l k]
/-- A signer takes the pass. -/
theorem Tied.pass (h : Tied X s res t u b) {j m n r out} (hs : u.1.stand j m = .passed out) (hm : s.runs j m = some n) :
    Tied X (s.pass j n r out.digest) (update res j (update (res j) n (some out))) (t.pass j m) u b := by
  obtain ⟨o, ho, hb⟩ := h.began j m n hm
  have k := h.take hs hb ho
  have judged : t.judged j m = some out.digest := (h.sound.passed j m out hs).1
  simp only [Track.pass, h.runs, hm, judged]
  exact { k with sound := k.sound, batch := by show update t.batch _ _ = _; rw [h.batch]; rfl }

/-! ## Code that the adversary runs -/
/-- Code below the notes, with no entry handed in. -/
def tracked {α : Type} (x : Prog (F.setting C C').Both (Both.Ans _) α) (t : F.Track C C') : Prog (F.setting C C').Both (Both.Ans _) (α × F.Track C C') :=
  x.serve (fun c t => (fun a => (a, t.see c a)) <$> drop c) t
theorem Alike.trans {t t' t'' : F.Track C C'} (a : Alike t t') (b : Alike t' t'') : Alike t t'' :=
  ⟨b.front.trans a.front, b.digest.trans a.digest, b.name.trans a.name⟩
/-- **Code with no call of an honest party keeps the tie.** -/
theorem Tied.tracked {α : Type} {x : Prog (F.setting C C').Both (Both.Ans _) α} (hx : x.Calls isUser 0) (h : Tied X s res t u b) :
    ∀ r ∈ (lawWith (Follow.entered X) (tracked x t) u).support, Tied X s res r.1.2 r.2 b ∧ Alike t r.1.2 := by
  induction x generalizing t u with
  | ret a => intro r hr; cases mem_lawWith_pure.1 hr; exact ⟨h, rfl, rfl, rfl⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih a (hx a) h r hr
  | ask c k ih =>
    intro r hr
    rw [Follow.tracked, ask_eq, serve_seq, serve_call] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    have plain : Plain c := by rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | trivial | exact absurd hx.1 (Nat.not_succ_le_zero 0)
    have : Tied X s res (t.see c z.1) z.2 b := by
      by_cases g : ∃ i n y, c = .inl (.give i n y)
      · obtain ⟨i, n, y, rfl⟩ := g
        cases mem_lawWith_pure.1 hz
        exact h
      · rw [drop_quiet fun i n y e => g ⟨i, n, y, e⟩, lawWith_call] at hz
        exact h.entered plain hz
    obtain ⟨a, c'⟩ := ih z.1 (by simpa using hx.2 z.1) this r hr
    exact ⟨a, (see_plain plain t _).1.trans c'⟩
section Moves
variable {Q Q' η α : Type} {A : Q → Type} {A' : Q' → Type} {draw : p.Party → Prog Q A (Option F.Dg)}
  {start : p.Party → F.Order ⊕ Bytes → Prog Q A (Option (F.Dg × ℕ))} {act : (c : (F.setting C C').Adv) → Prog Q A (Adv.Ans _ c)}
/-- Such code runs alike as moves of the adversary and below the ports. -/
theorem serve_tracked {H : (c : Q) → η → Prog Q' A' (A c × η)} {e : (c : (F.setting C C').Both) → Prog Q' A' (Both.Ans _ c)}
    (hact : ∀ c h, (act c).serve H h = (·, h) <$> e (.inr c)) {x : Prog (F.setting C C').Both (Both.Ans _) α} (hx : x.Calls isUser 0) (t : F.Track C C') (h : η) :
    (x.serve (fun c t => (fun a => (a, Track.see t c a)) <$> moves draw start act c) t).serve H h = (·, h) <$> (tracked x t).via e := by
  induction x generalizing t with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hx b) t)
  | ask c k ih =>
    have : (moves draw start act c).serve H h = (·, h) <$> (drop c).via e := by
      rcases c with (_ | _ | _ | _ | _ | _) | c <;> first | exact absurd hx.1 (Nat.not_succ_le_zero 0) | rfl | exact (hact c h).trans (congrArg _ (via_call ..).symm)
    simp only [tracked, ask_eq, via_bind, serve_seq, serve_call, serve_map, this, bind_map_left, map_bind, via_map, Functor.map_map]
    exact congrArg _ (funext fun r => ih r (by simpa using hx.2 r) _)
end Moves

end MoulinCores.Run.Follow
