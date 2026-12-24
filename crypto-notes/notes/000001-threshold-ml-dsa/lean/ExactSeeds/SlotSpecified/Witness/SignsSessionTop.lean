import ExactSeeds.SlotSpecified.Witness.SignsSession
import ExactSeeds.SlotBatch.Proof.Joined.SignsOnly
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsGuess
/-! # The session behind the code that hands calls on: batch, run and result -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.Behind
open Classical Finset Function Common Suite
open _root_.ExactSeeds.Joined.Specified.Witness.Signing.Behind
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash put real)
open SeedEngine.Specified (Lots)
open Joined.Proof.Keys (oneKey)
open Joined.Proof (Only)
open Prep.Design (program)
open Setup (toAll)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {A : Mat} {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
  {β : G.H → (Z.Y A).Beside} {ω : Lots (Z.Y A)} {g : (Z.low A).long.Streams} {told : Proof.Told Z A} {y : G.H → G.Wires}
  {u : Seat Z A × (S.J A).World} {x : (S.J A).Session} {k : ℕ}
/-- The calls that pass as they are. -/
def Passing : (S.J A).Calls → Prop
  | .inl (.inl _) => False
  | .inl (.inr _) | .inr (.verdict _ 0 _) => True
  | .inr x => ¬ Specified.Proof.Seat.Drives x
theorem equal_only {α : Type} {p : (S.J A).Caller α} (hp : Only Passing p) (u) : Equal (behind H a s β ω g told y) (oneKey H ∅ a s) p u := by
  refine Equal.all (ok := Passing) (fun c u h => ?_) ?_ u
  · rcases c with (_ | z) | c
    · exact h.elim
    · exact .call (k := fun _ => u.1) (behind_of (pass_oracle β ω g told y u.1 z))
    by_cases d : Specified.Proof.Seat.Drives c
    · cases c <;> try exact absurd d h
      rename_i i b m
      cases b
      · obtain ⟨f, e⟩ := pass_verdict β ω g told y u.1 i m
        exact .call (behind_of e)
      · exact absurd d h
    · exact .call (k := fun _ => u.1) (behind_of (pass_other β ω g told y u.1 d))
  · induction p with
    | ret => trivial
    | draw l f ih => exact fun b => ih b (hp b)
    | ask c f ih => exact ⟨by simp [hp.1], fun r => (ih r (hp.2 r)).mono (Nat.zero_le _)⟩
theorem only_steps (pk) : ∀ (n : ℕ) (v m), Only Passing (Setup.steps (J := S.J A) H pk n v m)
  | 0, _, _ => trivial
  | n + 1, v, m => by
    have ch (r w) : Only Passing (Protocol.challenges Γ (fun z => (pure (H z) : (S.J A).Caller Out)) pk r w) := by
      unfold Protocol.challenges
      split
      · exact Only.bind trivial fun _ => .map _ (.each _ fun _ => trivial)
      · trivial
    unfold Setup.steps
    split
    · trivial
    · trivial
    · exact (Only.toAll fun _ _ => id).bind fun _ => (ch ..).bind fun _ => (Only.call trivial).bind fun _ => only_steps pk n ..
theorem only_run (pk d) : Only Passing (x.run H pk d) :=
  (Only.toAll fun _ _ => id).bind fun _ => .ite (.pure _) ((Only.call trivial).bind fun _ => .ite
    ((Only.toAll fun _ _ => id).bind fun _ => only_steps ..) ((Only.pure _).bind fun _ => only_steps ..))

/-- Own entries stand in the reply. -/
theorem stands {P : (S.J A).E.Program} {o : G.H → (S.J A).Answer} (z : ∀ j, Zero P ((S.J A).holder j) (o j).engine.msg) {r j w}
    (e : P.when w = r + 1) (own : P.owner w = some ((S.J A).holder j)) : P.keep (r + 1) (∑ i, (o i).engine.msg) w = (o j).engine.msg w := by
  rw [SeedEngine.Setting.Program.keep, if_pos ⟨e, Nat.succ_ne_zero _, (owned own).2⟩, Finset.sum_apply]
  exact sum_eq_single j (fun i _ ne => z i w _ own ((S.J A).holder.injective.ne ne.symm)) fun n => absurd (mem_univ _) n
theorem reply_owned (loose : ∀ p i, (program x.y).owner (.prog p) = some i → (program x.y).bundle p = none) (o : G.H → (S.J A).Answer) {w i}
    (own : (program x.y).owner w = some i) : x.reply o w = (∑ j, (o j).engine.msg) w := by
  rw [Finset.sum_apply]
  cases w
  case prog p => simp only [Setup.Session.reply, loose p i own, Option.map_none, Option.getD_none]
  all_goals rfl
variable (loose : ∀ p i, (program x.y).owner (.prog p) = some i → (program x.y).bundle p = none) (X : x.Fits ∅ k) (fill : ∀ Q j r sent e m, (S.J A).X.read Q r e = some m → (∀ w, Q.when w = r → Q.owner w = some j → m w = sent w) →
  Z.fill A Q j r sent e = e)
include loose X fill
theorem equal_rounds : ∀ (left r : ℕ) (d o u), r + left = (program x.y).last →
    (∀ j, InStep (program x.y) ((S.J A).preparers x.y) r d j (o j) u) →
    Equal (behind H a s β ω g told y) (oneKey H ∅ a s) (x.rounds left r d o) u
  | 0, _, _, _, u, _, _ => equal_only ((Only.toAll fun _ _ => trivial).map _) u
  | left + 1, r, d, o, u, len, st => fun φ => by
    let m := (program x.y).keep (r + 1) (x.reply o)
    have read := X.read (r + 1) m (by omega) (by omega) (funext fun w => by
      simp only [m, SeedEngine.Setting.Program.keep]; split <;> rfl)
    unfold Setup.Session.rounds
    dsimp only
    rw [mean_lawWith_seq, mean_lawWith_seq, lawWith_call, lawWith_call, behind_of (pass_chain ..), mean_map]
    refine mean_congr _ fun z hz => ?_
    rw [one_hash] at hz
    obtain ⟨h, hh, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    obtain ⟨e, facts⟩ := all_asks (H := H) (a := a) (s := s) (β := β) (ω := ω) (g := g) (told := told) (y := y)
      (u := (u.1, (u.2.1.1, u.2.1.2.1, u.2.1.2.2.1, h.2), u.2.2))
      (I := fun v => v.2.1.2.2.2 (.chain (r + 1) d (x.write (r + 1) m)) = some h.1) ((S.J A).preparers x.y) (.round · 0 (x.write (r + 1) m))
      (fun j => InStep (program x.y) ((S.J A).preparers x.y) r d j (o j)) (InStep (program x.y) ((S.J A).preparers x.y) (r + 1) h.1.1)
      (fun j hj v i b => by
        obtain ⟨e, f⟩ := round_step (H := H) (a := a) (s := s) (β := β) (ω := ω) (g := g) (told := told) (y := y) hj b (by omega) i
          (fill _ _ _ _ _ _ read fun w c own => Eq.trans (by
            simp only [m, SeedEngine.Setting.Program.keep, reply_owned loose o own]) (stands (fun j => (st j).1) c own))
        exact ⟨e, fun z hz => ⟨(f z hz).1, (f z hz).2.1, fun l ne => ⟨((f z hz).2.2 l ne).step, fun _ => ((f z hz).2.2 l ne).step⟩⟩⟩)
      (fun j n _ => ⟨fun _ _ _ _ => rfl, fun c => absurd c n⟩) (by rw [(mem_ro _ hh).1]; exact update_self ..) st
    exact (e.bind fun z hz => equal_rounds left (r + 1) _ _ _ (by omega) (facts z hz).2) φ
omit loose X fill in
/-- The party waits for Join, and it has no book or the layer follows its run. -/
def Poised (P : (S.J A).E.Program) (rid : (S.J A).E.Dg) (j : G.H) (v : Seat Z A × (S.J A).World) : Prop :=
  Waits P j v ∧ ((v.2.1.1.party j).books = [] ∨ Follows P j false 0 rid 0 v)
omit loose X fill in
theorem Alike.ready {P rid j} {v v' : Seat Z A × (S.J A).World} (h : Alike j v v') (k : Poised P rid j v) : Poised P rid j v' :=
  ⟨by unfold Waits; rw [h.2.2.2.2]; exact k.1, k.2.imp (fun b => h.2.2.2.1 ▸ b) h.follows⟩
theorem equal_joins {rid} (mac : G.H → (S.J A).E.Mac) (h : ∀ j, j ∈ (S.J A).preparers x.y → Poised (program x.y) rid j u) :
    Equal (behind H a s β ω g told y) (oneKey H ∅ a s)
      (toAll ((S.J A).preparers x.y) (fun v => .join v 0 (mac v)) >>= x.rounds (program x.y).last 0 rid) u := by
  obtain ⟨e, facts⟩ := all_asks (H := H) (a := a) (s := s) (β := β) (ω := ω) (g := g) (told := told) (y := y) (u := u)
    (I := fun _ => True) ((S.J A).preparers x.y) (fun v => .join v 0 (mac v))
    (fun j v => j ∈ (S.J A).preparers x.y → Poised (program x.y) rid j v) (InStep (program x.y) ((S.J A).preparers x.y) 0 rid)
    (fun j hj v _ b => by
      obtain ⟨e, f⟩ := join_step (H := H) (a := a) (s := s) (β := β) (ω := ω) (g := g) (told := told) (y := y) (T := (S.J A).preparers x.y) (m := mac j) (b hj).1 (b hj).2
      exact ⟨e, fun z hz => ⟨trivial, (f z hz).1, fun l ne => ⟨fun c m => ((f z hz).2 l ne).ready (c m), fun _ => ((f z hz).2 l ne).step⟩⟩⟩)
    (fun j n _ => ⟨fun _ _ _ _ => rfl, fun c => absurd c n⟩) trivial h
  exact e.bind fun r h => equal_rounds loose X fill _ 0 _ _ _ (Nat.zero_add _) (facts r h).2
omit loose X fill in
theorem start_step {name z rid j} (parse : (S.J A).X.parse name = some z) (level : u.1.1.1.1.count = u.1.1.1.2.count)
    (table : u.2.1.2.2.2 (.name name) = some rid) (b : (u.2.1.1.party j).books = [] ∧ u.1.2 j = [] ∧ Waits z.prog j u) :
    Equal (behind H a s β ω g told y) (oneKey H ∅ a s) (asks (.start j name)) u ∧
      ∀ r ∈ (lawWith (behind H a s β ω g told y) (asks (.start j name)) u).support, (r.2.1.1.1.1.count = r.2.1.1.1.2.count ∧
        r.2.2.1.2.2.2 (.name name) = some rid) ∧ Poised z.prog rid j r.2 ∧ ∀ l ≠ j, Alike l u r.2 := by
  obtain ⟨f, e, k, named⟩ := pass_start β ω g told y u.1 j _ parse
  refine one_call e fun r hr => ⟨⟨(k _).2.1.trans (level.trans (k _).2.2.symm), one_table hr table⟩, ?_, fun l ne =>
    alike_of rfl hr (k _).1 (fun l ne => ?_) ne⟩
  · obtain ⟨-, e₁, e₂⟩ | ⟨macs, B, z', n, L, e₁, -, e₃, e₄, e₅, e₆⟩ := one_start table hr
    · exact ⟨fun n => by dsimp only; rw [e₂]; exact b.2.2 n, .inl (by dsimp only; rw [e₁]; exact b.1)⟩
    · obtain rfl : z = z' := Option.some.inj (parse.symm.trans e₃)
      refine ⟨fun n' => ?_, .inr ?_⟩
      · dsimp only
        rw [e₆]
        by_cases c : n' = n
        · subst c; exact .inr ⟨L, put_here .., congrArg (·.prog) e₄, e₅⟩
        · simpa only [put, update_self, update_of_ne c] using b.2.2 n'
      · obtain ⟨n₁, n₂, n₃⟩ := named rid macs
        unfold Follows
        dsimp only
        rw [e₁, n₁, b.2.1]
        rw [← level] at n₃
        exact ⟨fun _ => n₂, _, n₃, rfl, rfl, rfl⟩
  · obtain ⟨-, -, e⟩ | ⟨_, _, _, _, _, -, -, -, -, -, e⟩ := one_start table hr
    · exact congrFun e l
    · exact (congrFun e l).trans (put_away _ _ _ ne)
theorem equal_named (ν) (mac : (G.H → (S.J A).Answer) → G.H → (S.J A).E.Mac) (early : Early u.2) (level : Level u.1) :
    Equal (behind H a s β ω g told y) (oneKey H ∅ a s) (call (R := (S.J A).Answers) (.inl (.inl (.name (x.name ν)))) >>= fun rid =>
      toAll ((S.J A).preparers x.y) (.start · (x.name ν)) >>= fun b =>
        toAll ((S.J A).preparers x.y) (fun v => .join v 0 (mac b v)) >>= x.rounds (program x.y).last 0 rid) u := by
  obtain ⟨z, parse, -, get, -⟩ := X.parse ν
  have prog : z.prog = program x.y := ((S.J A).π.ok _ _ get).2.symm
  obtain ⟨e, facts⟩ := one_call (H := H) (a := a) (s := s) (u := u) (pass_name β ω g told y u.1 (x.name ν))
    (Q := fun r => Early r.2.2 ∧ Level r.2.1 ∧ r.2.2.1.2.2.2 (.name (x.name ν)) = some r.1) fun r hr => ⟨one_early early trivial hr, level, by
      rw [one_hash] at hr
      obtain ⟨h, hh, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (congrFun (mem_ro _ hh).1 _).trans (update_self ..)⟩
  refine e.bind fun r₂ h₂ => ?_
  obtain ⟨early, level, table⟩ := facts r₂ h₂
  obtain ⟨e, facts⟩ := all_asks (H := H) (a := a) (s := s) (β := β) (ω := ω) (g := g) (told := told) (y := y) (u := r₂.2)
    (I := fun v => v.1.1.1.1.count = v.1.1.1.2.count ∧ v.2.1.2.2.2 (.name (x.name ν)) = some r₂.1) ((S.J A).preparers x.y) (.start · (x.name ν))
    (fun j v => (v.2.1.1.party j).books = [] ∧ v.1.2 j = [] ∧ Waits z.prog j v)
    (fun j _ v => j ∈ (S.J A).preparers x.y → Poised z.prog r₂.1 j v) (fun j _ v i b => by
      obtain ⟨e, f⟩ := start_step (H := H) (a := a) (s := s) (β := β) (ω := ω) (g := g) (told := told) (y := y) parse i.1 i.2 b
      refine ⟨e, fun r hr => ⟨(f r hr).1, fun _ => (f r hr).2.1, fun l ne => ⟨fun c => ?_, fun _ c m => ((f r hr).2.2 l ne).ready (c m)⟩⟩⟩
      have like := (f r hr).2.2 l ne
      exact ⟨like.2.2.2.1 ▸ c.1, like.1.trans c.2.1, (like.ready (rid := r₂.1) ⟨c.2.2, .inl c.1⟩).1⟩)
    (fun j n _ m => absurd m n) ⟨level.1, table⟩ fun j => ⟨early.1 j, level.2 j, fun n => .inl (early.2 _ n)⟩
  exact e.bind fun r₃ h₃ => equal_joins loose X fill _ (prog ▸ (facts r₃ h₃).2)
theorem equal_batch (early : Early u.2) (level : Level u.1) : Equal (behind H a s β ω g told y) (oneKey H ∅ a s) x.batch u := by
  obtain ⟨e, facts⟩ := all_asks (H := H) (a := a) (s := s) (β := β) (ω := ω) (g := g) (told := told) (y := y) (u := u)
    (I := fun v => Early v.2 ∧ Level v.1) ((S.J A).preparers x.y) .draw (fun _ _ => True) (fun _ _ _ => True) (fun j _ v i _ => by
      obtain ⟨f, e, k⟩ := pass_draw β ω g told y v.1 j
      exact one_call e fun r hr => ⟨⟨one_early i.1 trivial hr, k _ i.2⟩, trivial, fun _ _ => ⟨id, fun _ => id⟩⟩)
    (fun _ _ _ => trivial) ⟨early, level⟩ fun _ => trivial
  unfold Setup.Session.batch
  exact e.bind fun r h => equal_named loose X fill _ _ (facts r h).1.1 (facts r h).1.2
omit loose X fill

theorem _root_.ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.asSession : AsSession := by
  intro Γ G S Z H rho s k k' x β told y ω g A fits X same fill
  have loose (p i) (own : (program x.y).owner (.prog p) = some i) : (program x.y).bundle p = none := by
    obtain ⟨z, parse, -, get, -⟩ := X.parse (Classical.arbitrary _)
    have prog : program x.y = z.prog := ((S.J A).π.ok _ _ get).2
    have sh : z.prog.Shape (S.J A).X := (fits.programs _ _ parse).2.2.1
    rw [prog] at own ⊢
    by_contra n
    obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 n
    have := (sh.packs p b e).2
    simp only [SeedEngine.Setting.Program.owner] at own
    unfold SeedEngine.Setting.Program.Packs at this
    split at own <;> simp_all
  let v₀ : Seat Z A := (notes₀ _ ω.2, fun _ => [])
  obtain ⟨f, e, kept⟩ := pass_fix β ω g told y v₀ (fun _ => x.table) x.streams x.key
  let t := SeedEngine.Setting.Answers.table fun u => (Z.low A).read (program x.y) u
    (SeedEngine.Specified.given {(S.J A).E.plus} (Classical.arbitrary _) v₀.1.2.1.1 g (fun _ => .inr told) (.inl u))
  let st := Use.table fun u => Z.read A u ((Z.low A).lengthened v₀.1.2.1.1 (Z.spot A u) (told _))
  let x' : (S.J A).Session := { x with table := t, streams := st, key := y }
  have one : (fun P => SeedEngine.Setting.Answers.table fun u => (Z.low A).read P u (SeedEngine.Specified.given {(S.J A).E.plus}
      (Classical.arbitrary _) v₀.1.2.1.1 g (fun _ => .inr told) (.inl u))) = fun _ => t := funext fun P => by rw [same P (program x.y)]
  replace e := e.trans (congrArg (fun q => (fun a => (a, f a)) <$> call (R := (S.J A).Answers) (.inr (.fix q st y))) one)
  refine ⟨t, st, ?_⟩
  let pk : Online.Key := ((rho, A), image A s)
  let rest : (S.J A).Caller (Option Sig) := (toAll x.S (.approve · x.msg) >>= fun _ => x.batch) >>= x.run H pk
  have split (z : (S.J A).Session) (h : z.run H pk = x.run H pk) (b : z.batch = x.batch) (m : z.S = x.S ∧ z.msg = x.msg) : z.sign H pk =
      call (R := (S.J A).Answers) (.inr (.fix (fun _ => z.table) z.streams z.key)) >>= fun _ => rest := by
    simp only [Setup.Session.sign, Setup.Session.prepare, rest, h, b, m.1, m.2, LawfulMonad.bind_assoc]
  have rounds (n r d o) : x'.rounds n r d o = x.rounds n r d o := by
    induction n generalizing r d o with
    | zero => rfl
    | succ n ih => simp only [Setup.Session.rounds, ih]; rfl
  have batch : x'.batch = x.batch := by simp only [Setup.Session.batch, rounds]; rfl
  let bad (o : Option Sig) (w : (S.J A).State) : ℝ≥0∞ :=
    ind ¬ Delivered H (rho, A) s x.msg (o, {z | w.Given H ∅ (rho, A) s z.1 z.2}, {m | w.Signed ∅ m})
  have le : typedFails H (rho, A) s (typed ω g (handed told y (raised H β x pk))) ≤
      mean ((real (S.J A).X).law (Setup.play H ∅ (rho, A) s (x'.sign H pk))) fun r => bad r.1 r.2 := by
    rw [typedFails, Joined.Proof.Keys.Ends.mean_play H ∅ s (rho, A) _ fun o w => ind ¬ DoneAlone H (rho, A) s o w,
      Joined.Proof.Keys.Ends.mean_play H ∅ s (rho, A) _ bad]
    refine mean_mono _ fun w hw => ?_
    have early : Early w := by
      obtain ⟨e, he, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
      obtain ⟨h, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
      obtain ⟨t, -, he⟩ := (PMF.mem_support_bind_iff _ _ _).1 he
      obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
      rw [(PMF.mem_support_pure_iff _ _).1 hw]
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    have shape : typed ω g (handed told y (raised H β x pk)) =
        (fun r => (x.msg, r.1.getD ⟨[], 0, 0⟩)) <$> (x.sign H pk).serve (pass β ω g told y) v₀ := by
      simp only [typed, handed, raised, via_map, serve_map, Functor.map_map, serve_via, serve_call]
      rfl
    rw [shape, mean_lawWith_map, mean_lawWith_serve, split x rfl rfl ⟨rfl, rfl⟩, split x' rfl batch ⟨rfl, rfl⟩, mean_lawWith_seq,
      mean_lawWith_seq, lawWith_call, lawWith_call]
    refine (congrArg (mean · _) (behind_of (H := H) (a := (rho, A)) (s := s) (u := (v₀, w)) e)).trans_le ?_
    rw [mean_map]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨e₁, facts⟩ := all_asks (H := H) (a := (rho, A)) (s := s) (β := β) (ω := ω) (g := g) (told := told) (y := y) (u := (f r.1, r.2))
      (I := fun v => Early v.2 ∧ Level v.1) x.S (.approve · x.msg) (fun _ _ => True) (fun _ _ _ => True)
      (fun j _ v i _ => one_call (pass_other β ω g told y v.1 id) fun r hr =>
        ⟨⟨one_early i.1 trivial hr, i.2⟩, trivial, fun _ _ => ⟨id, fun _ => id⟩⟩) (fun _ _ _ => trivial)
      ⟨one_early early trivial hr, by rw [Level, (kept _).1, (kept _).2]; exact ⟨rfl, fun _ => rfl⟩⟩ fun _ => trivial
    have all := (e₁.bind (f := fun _ => x.batch) fun z hz => equal_batch loose X fill (facts z hz).1.1 (facts z hz).1.2).bind
      (f := x.run H pk) fun z _ => equal_only (only_run pk z.1) z.2
    refine le_trans (mean_mono _ fun z _ => ind_mono fun n ⟨σ, e, given, signed, ok⟩ => n ?_) (all fun o w => bad o w.1.1).le
    rw [show z.1 = some σ from e]
    exact ⟨signed, given, ok⟩
  refine le.trans ?_
  have sum := congrArg ENNReal.toReal (mean_ind_add_not ((real (S.J A).X).law (Setup.play H ∅ (rho, A) s (x'.sign H pk))) fun r =>
    Delivered H (rho, A) s x.msg (r.1, {z | r.2.Given H ∅ (rho, A) s z.1 z.2}, {m | r.2.Signed ∅ m}))
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at sum
  rw [Setup.Session.delivers, Setup.outcome, ← mean_ind, mean_map, ← ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (eq_sub_of_add_eq' sum).le
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing.Behind
