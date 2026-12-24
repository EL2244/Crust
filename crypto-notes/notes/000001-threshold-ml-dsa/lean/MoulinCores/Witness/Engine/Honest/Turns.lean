import MoulinCores.Witness.Engine.Honest.Meet
import SeedEngine.Proof.Sharing
import Common.Threshold.Proof.Fixed

/-! # The moves before the message, under fixed functions -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key} {α β : Type}
  {s : F.Home ∅ C'} {f : (F.setting ∅ C').Func}

theorem plain_port (m : Prog (F.setting ∅ C').Both (Both.Ans _) α) : plain H T (port m) = m := by
  rw [plain, port, via_via]; simp only [via_call]; exact via_self m
theorem plain_bind (m : F.Code (F.setting ∅ C').Both (Both.Ans _) α) (k : α → F.Code (F.setting ∅ C').Both (Both.Ans _) β) :
    plain H T (m >>= k) = plain H T m >>= fun a => plain H T (k a) := via_bind ..
theorem plain_map (m : F.Code (F.setting ∅ C').Both (Both.Ans _) α) (k : α → β) : plain H T (k <$> m) = k <$> plain H T m := via_map ..
theorem step_turn (x s f) : step X N H T hash key (.inr x) (s, f) =
    (lawWith (host X.profile X.matching hash) (plain H T (turn N (F.runPorts ∅ C') key x s)) f).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem pass_eq (z) : (F.runPorts ∅ C').pass z = handOn (fun _ => ()) z := by cases z <;> rfl
theorem step_engine (z s f) : step X N H T hash key (.inr (.engine z)) (s, f) =
    (lawWith (host X.profile X.matching hash) (handOn (fun _ => ()) z) f).map fun r => (r.1, s, r.2) := by
  rw [step_turn, turn, plain_map, plain_port, pass_eq, lawWith_map, PMF.map_comp]; rfl
/-- Calls of the engine leave the memory of the signers. -/
theorem law_engine (m : (F.setting ∅ C').Acts α) (s f) : lawWith (step X N H T hash key) (m.via fun z => ask (.inr (.engine z))) (s, f) =
    (lawWith (host X.profile X.matching hash) (m.via (handOn (fun _ => ()))) f).map fun r => (r.1, s, r.2) := by
  induction m using Prog.induction_do generalizing f with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs γ l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc x k ih =>
    simp only [via_bind, via_call]
    rw [lawWith_seq, lawWith_seq, ask, lawWith_call, step_engine, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem step_fix (k) : step X N H T hash key (.inr (.engine (.fix k))) (s, f) = .pure ((), s, { f with known := some (f.known.getD k) }) := by
  rw [step_engine, show handOn (fun _ => ()) (Adv.fix k) = call (R := Both.Ans _) (Sum.inr (Adv.fix k)) from rfl, lawWith_call]
  exact PMF.pure_map ..
theorem step_draw (j) (hk : s.desk.book.key ≠ none) (hf : f.known.isSome) : step X N H T hash key (.inr (.draw j)) (s, f) =
    (unif F.Dg).map fun a => (some a, { s with salts := update s.salts j (s.salts j + 1) },
      { f with count := update f.count j (f.count j + 1), salt := update f.salt j (some a), stood := update f.stood j f.store }) := by
  rw [step_turn, turn, if_neg hk, plain_map, plain_port, lawWith_map]
  erw [lawWith_call]
  rw [host, user, if_pos ⟨notMem_empty _, hf⟩, Threshold.Witness.fixed_map, show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
  simp only [PMF.map_comp]; rfl

variable (X) in
/-- The record of a new name. -/
def fresh (f : (F.setting ∅ C').Func) (o : F.Order) : (F.setting ∅ C').Record :=
  let y := o.request (X.layout o)
  ⟨.inl o, y, fun k c => ((y.prog.reads k c).bind fun _ => ((f.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
    f.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
/-- The functionality after `j` has joined. -/
def joined (f : (F.setting ∅ C').Func) (rid : F.Dg) (B : (F.setting ∅ C').Record) (j : p.Party) (w : F.Index → Vec 6 Fq) : (F.setting ∅ C').Func :=
  { f with
    salt := update f.salt j none, records := update f.records rid (some { B with priv := update B.priv j (some w) })
    stand := put f.stand j (f.count j) (.joined rid) }
/-- The tag keys are in the store, if the frame has tags. -/
def Tagged (t : (F.setting ∅ C').Store) : Prop := F.tagged → (∀ i, (t .low i).isSome) ∧ ∀ i, (t .high i).isSome
theorem host_start {o : F.Order} {j w} (ho : o.size ≤ F.most) (rd : ∀ k x, (o.program' (X.layout o)).reads k x = none)
    (hj : j ∈ F.preparers o.crew) (hs : f.salt j = some (o.salt j)) (hn : ∀ i, (f.stood j (.short ⟨16, by omega⟩) i).isSome)
    (tg : Tagged (f.stood j))
    {B} (hB : (f.records (hash (.name (.inl o)))).getD (fresh X f o) = B) (hx : B.x = .inl o) (hp : B.priv j = none) :
    host X.profile X.matching hash (.inl (.start j (.inl o) w)) f =
      .pure (some (hash (.name (.inl o)), f.count j), joined f (hash (.name (.inl o))) B j w) := by
  have fits : (o.request (X.layout o)).Fits j (f.salt j) w
      (fun g k o => if f.holds j g then ((f.made g).bind (· k o)).bind (·.1) else none) (f.stood j) := by
    refine ⟨hj, hs, trivial, fun k l h => ?_, fun k x a h => (by cases (rd k x).symm.trans h), fun k x _ h => (by
      rw [show (o.request (X.layout o)).prog.reads k x = none from rd k x] at h; cases h)⟩
    cases k with
    | short n => obtain ⟨n, hn'⟩ := n; obtain rfl : n = 16 := h.2; exact hn l
    | low => exact (tg h.1).1 l
    | high => exact (tg h.1).2 l
    | _ => exact l.elim
  simp only [host, user, Rules.profile, if_pos ho, if_pos fits]
  subst hB
  exact congrArg PMF.pure (if_pos ⟨hx, hp⟩)

/-- The noise of a signer that joins. -/
def noiseLaw (s : F.Home ∅ C') (s' : F.Front) (j : p.Party) (o : F.Order) : PMF (F.Index → Pair) :=
  each F.most fun a => if o.Has .attempts a then
    p.noise (s.share j (p.signers o.crew) ((s'.desk.book.requests[s.number o]?.getD (s.request o)).nonce a)) 0 else pure 0
theorem step_start_signer {o : F.Order} {j s' b} {f' : (F.Index → Vec 6 Fq) → (F.setting ∅ C').Func} (hj : j ∈ p.signers o.crew)
    (hs : s.join N ∅ j o = some s') (hf : ∀ w, host X.profile X.matching hash (.inl (.start j (.inl o) w)) f = .pure (some b, f' w)) :
    step X N H T hash key (.inr (.start j (.inl o))) (s, f) = (noiseLaw s s' j o).map fun y => (some b, { s with
      toFront := s', noise := fun a => if h : a.1 = s.number o ∧ a.2 < F.most then update (s.noise a) j (modq (y ⟨a.2, h.2⟩).1) else s.noise a },
      f' fun a => image key.1.2 (y a)) := by
  rw [step_turn, turn, if_pos hj]
  simp only [hs, plain_bind, plain_port]
  rw [show plain H T (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [lawWith_seq]
  erw [lawWith_call, hf, PMF.pure_bind]
  exact PMF.pure_map ..
theorem step_start_helper {o : F.Order} {j b f'} (hj : j ∉ p.signers o.crew)
    (hf : host X.profile X.matching hash (.inl (.start j (.inl o) 0)) f = .pure (some b, f')) :
    step X N H T hash key (.inr (.start j (.inl o))) (s, f) = .pure (some b, s, f') := by
  rw [step_turn, turn, if_neg hj, plain_map, plain_port, lawWith_map]
  erw [lawWith_call, hf, PMF.pure_map, PMF.pure_map]
theorem step_collect {j m n r out} (h₁ : s.runs j m = some n) (h₂ : s.desk.book.requests[n]? = some r) (h₃ : s.desk.book.status j n = .joined)
    (h₄ : f.stand j m = .passed out) : step X N H T hash key (.inr (.collect j m)) (s, f) =
    .pure (True, { s with toFront := s.pass j n r out.digest, results := update s.results j (update (s.results j) n (some out)) }, f) := by
  rw [step_turn, turn]
  simp only [h₁, h₂, Option.bind_some, Option.map_some, if_pos h₃, plain_bind, plain_port]
  rw [lawWith_seq]
  erw [lawWith_call]
  rw [host, user, h₄]
  erw [PMF.pure_bind]
  exact PMF.pure_map ..

theorem put_other {G : Setting} (t : G.Store) {k k'} (e : k' ≠ k) (l v y) : t.put k l v y k' = t k' := by
  unfold Store.put; split_ifs
  exacts [update_of_ne e .., rfl]
theorem put_apply {G : Setting} (t : G.Store) (k l v y) (hv : v ∈ (G.kind k).W)
    (hy : (G.kind k).pts.Shares ((G.kind k).slot (G.lasSlot k l)) Set.univ G.f y v) (l') :
    t.put k l v y k l' = if l' = l ∧ t k l = none then some (v, y) else t k l' := by
  unfold Store.put
  by_cases z : t k l = none <;> simp [z, hv, hy, update_apply]
variable (F C') in
/-- The values of the lasting wires. -/
def lasOf (key : Key) : (F.setting ∅ C').Lass := (handOf (F := F) (C' := C') key (default, 0)).las
/-- The store holds the key. -/
def Stored (key : Key) (t : (F.setting ∅ C').Store) : Prop := (∀ i, (t (.short ⟨16, by omega⟩) i).isSome) ∧ t.at none = lasOf F C' key
/-- It holds the tag keys too. -/
def Filled (key : Key) (t : (F.setting ∅ C').Store) : Prop := Stored key t ∧ Tagged t
theorem step_key (ht : KeyTest key.2.1) (hf : f.store = fun _ _ => none) : ∃ t, (Stored key t ∧ (∀ i, t .low i = none) ∧ ∀ i, t .high i = none) ∧
    step X N H T hash key (.inr (.key default 0)) ({}, f) =
      .pure (some key.pub, { desk := { book := { key := some key.pub, keyed := True } } }, { f with store := t }) := by
  let v (i : F.Position × Entry) := F.short.alg (key.2.1 i.2)
  let y (i : F.Position × Entry) := F.short.pts.fill (F.short.slot i.1) C'.1 (v i) 0
  have loop (l : List (F.Position × Entry)) (f : (F.setting ∅ C').Func) : lawWith (host X.profile X.matching hash)
      (l.forM fun i => (F.runPorts ∅ C').store i (v i) (y i)) f =
      .pure ((), { f with store := l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) f.store }) := by
    induction l generalizing f with
    | nil => rfl
    | cons i l ih =>
      erw [lawWith_seq, lawWith_call, PMF.pure_bind]
      exact ih _
  let I (t : (F.setting ∅ C').Store) := (∀ k, k ≠ .short ⟨16, by omega⟩ → ∀ i, t k i = none) ∧
    ∀ i, t (.short ⟨16, by omega⟩) i = none ∨ t (.short ⟨16, by omega⟩) i = some (v i, y i)
  have put (l : List (F.Position × Entry)) (t : (F.setting ∅ C').Store) (h : I t) :
      let t' := l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) t
      I t' ∧ ∀ i, (i ∈ l ∨ (t (.short ⟨16, by omega⟩) i).isSome) → (t' (.short ⟨16, by omega⟩) i).isSome := by
    induction l generalizing t with
    | nil => exact ⟨h, fun i hi => hi.resolve_left List.not_mem_nil⟩
    | cons i l ih =>
      have sh : (F.kind (.short ⟨16, by omega⟩)).pts.Shares (F.short.slot i.1) Set.univ p.f (y i) (v i) := by
        have := (Proof.fills _ _ F.short.pts _ (F.short.isSlot i.1) C'.1 (v i) 0).1
        rwa [C'.2] at this
      have ap := put_apply t (.short ⟨16, by omega⟩) i (v i) (y i) ⟨_, rfl⟩ sh
      have := ih (t.put (.short ⟨16, by omega⟩) i (v i) (y i)) ⟨fun k e i' => by rw [put_other t e]; exact h.1 k e i', fun i' => by
        rw [ap]; split_ifs with z
        exacts [.inr (by rw [z.1]), h.2 _]⟩
      refine ⟨this.1, fun i' hi => this.2 i' ?_⟩
      by_cases e : i' ∈ l
      · exact .inl e
      refine .inr ?_
      rw [ap]; split_ifs with z
      · rfl
      · by_cases e' : i' = i
        · subst e'; exact Option.isSome_iff_ne_none.2 fun x => z ⟨rfl, x⟩
        · simpa [e, e'] using hi
  have := put univ.toList f.store (by rw [hf]; exact ⟨fun _ _ _ => rfl, fun _ => .inl rfl⟩)
  refine ⟨_, ⟨⟨fun i => this.2 i (.inl (mem_toList.2 (mem_univ i))), funext fun k => funext fun i => ?_⟩, this.1.1 .low nofun, this.1.1 .high nofun⟩, ?_⟩
  · cases k with
    | short n =>
      obtain ⟨n, hn⟩ := n
      by_cases e : n = 16
      · subst e
        rcases this.1.2 i with x | x
        · have := this.2 i (.inl (mem_toList.2 (mem_univ i))); rw [x] at this; cases this
        · simp only [Store.at, x]; rfl
      · simp only [Store.at, this.1.1 (.short ⟨n, hn⟩) (fun x => e (by cases x; rfl)) i]; exact (if_neg e).symm
    | low => simp only [Store.at, this.1.1 .low nofun i]; rfl
    | high => simp only [Store.at, this.1.1 .high nofun i]; rfl
    | _ => exact i.elim
  · rw [step_turn, turn, if_neg not_false]
    simp only [if_pos ht, Option.isSome_some, if_true, plain_bind]
    rw [lawWith_seq, show plain H T (univ.toList.forM fun i => port _) = univ.toList.forM fun i => (F.runPorts ∅ C').store i (v i) (y i) from ?_,
      loop, PMF.pure_bind]
    · exact PMF.pure_map ..
    · induction (univ : Finset (F.Position × Entry)).toList with
      | nil => rfl
      | cons i l ih => erw [plain_bind, plain_port]; exact congrArg _ (funext fun _ => ih)

end MoulinCores.Run.Honest
