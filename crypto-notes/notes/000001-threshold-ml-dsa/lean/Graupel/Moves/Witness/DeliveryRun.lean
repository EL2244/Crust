import Graupel.Moves.Witness.Claims
import Graupel.Moves.Witness.DeliverySpec
import Graupel.Proof.Delivery.SomeOnly
import Graupel.Proof.Delivery.TieFreshBase
import Graupel.Witness.Resharing.Signs
/-! # A signing run at the last committee, beside the signing game -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_each_eq requested)
open Graupel.Live (Record firstRounds lastRound lucky Lucky Failed dealtBy)
open Graupel.Luck.Tie (Only only_via)
open Graupel.Reshare.Control (Beside Tame carried raised inner tame_first tame_last plays_carried low_coefficients)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {α β : Type} {g : (z : Query kem.CT) → z.Ans} {w : Conf F}
  {c : L.Place} {t : Task} {I : Finset Attempt} {msg : Bytes}

/-! ## The log with the moves in run 0 -/
def hush : Threshold.Event (scheme F) → Threshold.Event (scheme F)
  | .step i run x o n => .step i (if run < 3 then run else 0) x o n
  | e => e
/-- The state whose log lists each step of a run from 3 on as a step of run 0. -/
def hushed (w : Conf F) : Conf F := { w with log := ⟨w.log.pub, w.log.events.map hush⟩ }
theorem hushed_corrupt : (hushed w).log.Corrupt = w.log.Corrupt := funext fun i => propext
  ⟨fun m => by obtain ⟨_ | _, m, e⟩ := List.mem_map.1 m <;> cases e; exact m, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩
theorem hushed_started {i run x} : (hushed w).log.Started i run x ↔ ∃ n, (if n < 3 then n else 0) = run ∧ w.log.Started i n x :=
  ⟨fun ⟨o, n, m⟩ => by obtain ⟨_ | _, m, e⟩ := List.mem_map.1 m <;> cases e; exact ⟨_, rfl, o, n, m⟩,
    fun ⟨_, e, o, n, m⟩ => ⟨o, n, List.mem_map.2 ⟨_, m, e ▸ rfl⟩⟩⟩
/-- The move is an oracle call, or a step in run 1 or 2. -/
def Inside : Move (scheme F) → Prop | .oracle _ => True | .step _ run _ => run = 1 ∨ run = 2 | _ => False
theorem plays_hushed {p : Player F α} {P} (only : Only Inside p) (h : Plays g p (hushed w) P) : Plays g p w fun r => P (r.1, hushed r.2) := by
  induction p generalizing w with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (only b) (h b m)
  | ask x k ih =>
    rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · exact ih _ (only.2 _) h
    swap; · exact only.1.elim
    swap; · exact only.1.elim
    have low : (if run < 3 then run else 0) = run := if_pos (by have := only.1; unfold Inside at this; omega)
    have add (o n) : (hushed w).log.add (.step i run x o n) = (hushed { w with log := w.log.add (.step i run x o n) }).log :=
      congrArg (fun r => Log.add _ (.step i r x o n)) low.symm
    have counts (w : Conf F) : blocks (hushed w).log = blocks w.log ∧ attempts (hushed w).log = attempts w.log ∧
        requests (hushed w).log = requests w.log := by
      refine ⟨?_, Set.ext fun _ => exists_congr fun _ => ⟨fun ⟨_, r, I, s, u⟩ => let ⟨n, _, s⟩ := hushed_started.1 s; ⟨n, r, I, s, u⟩,
        fun ⟨_, r, I, s, u⟩ => ⟨_, r, I, hushed_started.2 ⟨_, rfl, s⟩, u⟩⟩, ?_⟩
      all_goals
        refine congrArg List.sum (List.map_map.trans (List.map_congr_left fun e _ => ?_))
        rcases e with ⟨_, _, (_ | _ | _ | _ | (_ | _) | _) | _, _, _⟩ | _ <;> rfl
    have same : Steps F (hushed w).log i run x ↔ Steps F w.log i run x := by
      refine and_congr (by rw [hushed_corrupt]) (and_congr ?_ (imp_congr_right fun _ => forall_congr' fun _ => not_congr
        (hushed_started.trans ⟨fun ⟨n, e, s⟩ => ?_, fun s => ⟨_, low, s⟩⟩)))
      · obtain ⟨a, b, d⟩ := counts { w with log := w.log.add (.step i run x (Sum.inr Reply.refused) []) }
        exact and_congr (iff_of_eq (congrArg (· ≤ _) ((congrArg blocks (add ..)).trans a))) (and_congr (iff_of_eq (congrArg (Set.ncard · ≤ _)
          ((congrArg attempts (add ..)).trans b))) (iff_of_eq (congrArg (· ≤ _) ((congrArg requests (add ..)).trans d))))
      · have := only.1
        unfold Inside at this
        obtain rfl : n = run := by split_ifs at e <;> omega
        exact s
    have h := sure_bind.1 h
    refine sure_bind.2 ?_
    erw [Model.answer.eq_2] at h ⊢
    by_cases ok : Steps F w.log i run x
    · erw [if_pos (same.2 ok), hushed_corrupt] at h
      erw [if_pos ok]
      refine sure_bind.2 ((sure_bind.1 h).mono fun _ u => sure_bind.2 ((sure_bind.1 u).mono ?_))
      rintro ⟨⟨y, s⟩, z⟩ v
      exact ih _ (only.2 _) ((congrArg (fun l => Plays g (k (some y)) ⟨l, _, z⟩ P) (add y.1 y.2)).mp v)
    · erw [if_neg (mt same.1 ok)] at h
      erw [if_neg ok]
      exact ih _ (only.2 _) h

/-! ## The coordinator of the signing game, at committee c -/
variable (F) in
/-- A coordinator of the signing game for the functions F', run at committee c. -/
def up (F' : Prims E L kem.CT) (c : L.Place) (p : Graupel.Control.Player F'.base (L.t c) (L.n c) α) : Player F α := lifted F (carried F' c p)
section
variable {F' : Prims E L kem.CT}
theorem up_bind (p) (f : α → Graupel.Control.Player F'.base (L.t c) (L.n c) β) : up F F' c (p >>= f) = up F F' c p >>= fun a => up F F' c (f a) :=
  (congrArg _ (via_bind ..)).trans (via_bind ..)
theorem up_map (p) (f : α → β) : up F F' c (f <$> p) = f <$> up F F' c p := (congrArg _ (via_map ..)).trans (via_map ..)
theorem up_asks (p : Prog Oracle Oracle.Ans α) : up F F' c (Graupel.Control.asks F'.base _ _ p) = asks F (hashes p) := by
  simp only [up, lifted, carried, Graupel.Control.asks, asks, hashes, via_via]; rfl
theorem up_pure (a : α) : up F F' c (pure a) = pure a := rfl
theorem up_step (j run x) : up F F' c (call (Move.step j run x)) = Option.map (fun y : (Output ⊕ Reply kem.CT) × _ =>
    let o := y.1.elim id fun _ => Output.refused; (o, Graupel.notes o)) <$> call (Move.step (S := scheme F) (c, j) (run + 1) (raised c x)) := rfl
theorem up_round (run x l) : up F F c (Graupel.Control.round F.base _ _ run x l) = up F F' c (Graupel.Control.round F'.base _ _ run x l) := by
  induction l with
  | nil => exact (up_pure _).trans (up_pure _).symm
  | cons j l ih =>
    simp only [Graupel.Control.round, up_bind, up_pure, ih]
    exact congrArg (· >>= _) ((up_step ..).trans (up_step ..).symm)
attribute [local irreducible] up each in
theorem up_first (pk) : up F F c (firstRounds F.base _ _ pk t I msg) = up F F' c (firstRounds F'.base _ _ pk t I msg) := by
  have code {γ : Type} {p : Code E γ} (h : Luck.Some.Only (∃ z, · = .oracle z) p) :
      p.via (primitives F.base fun _ => 0) = p.via (primitives F'.base fun _ => 0) := h.via_eq (by rintro _ ⟨_, rfl⟩; rfl)
  have ora (z) : ∃ z', Call.oracle (E := E) z = .oracle z' := ⟨z, rfl⟩
  have first : up F F c (requested F.base _ _ pk t I msg t.signers.toList) = up F F' c (requested F'.base _ _ pk t I msg t.signers.toList) := by
    simp only [requested, Graupel.Control.prepare, up_bind, up_map, up_pure, up_round (F' := F')]
  unfold firstRounds
  rw [up_bind, up_bind, first]
  refine bind_congr fun ⟨⟨rid, x⟩, r⟩ => ?_
  simp only [up_bind, up_asks, up_pure, up_round (F' := F')]
  rw [code (Luck.Some.only_digest ora ..), code (Luck.Some.only_each fun _ => Luck.Some.only_each fun _ => Luck.Some.only_unmask ora ..)]
  refine bind_congr fun _ => bind_congr fun _ => congrArg (fun p => asks F (hashes p) >>= _) (code (Luck.Some.only_each fun a => ?_))
  split_ifs; swap; · trivial
  refine (Luck.Some.only_openAll (fun _ _ => Luck.Some.only_oracle ora _) ..).bind fun o => ?_
  cases o
  exacts [trivial, (Luck.Some.only_offset ora ..).map]
theorem up_last (pk x) : up F F c (lastRound F.base _ _ pk t x) = up F F' c (lastRound F'.base _ _ pk t x) := by
  simp only [lastRound, up_bind, up_asks, up_round (F' := F')]
theorem inside_bind {p} {f : α → Graupel.Control.Player F'.base (L.t c) (L.n c) β} (h : Only Inside (up F F' c p))
    (h' : ∀ a, Only Inside (up F F' c (f a))) : Only Inside (up F F' c (p >>= f)) := up_bind p f ▸ h.bind h'
theorem inside_asks (p : Prog Oracle Oracle.Ans α) : Only Inside (up F F' c (Graupel.Control.asks F'.base _ _ p)) := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨trivial, ih⟩
theorem inside_round {run} (h : run = 0 ∨ run = 1) (x l) : Only Inside (up F F' c (Graupel.Control.round F'.base _ _ run x l)) := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    exact inside_bind (p := call (Move.step j run x)) ⟨h.imp (congrArg (· + 1)) (congrArg (· + 1)), fun _ => trivial⟩
      fun _ => inside_bind ih fun _ => trivial
theorem inside_first (pk) : Only Inside (up F F' c (firstRounds F'.base _ _ pk t I msg)) :=
  have a {x l} := inside_round (F := F) (F' := F') (c := c) (.inl rfl) x l
  have b {x l} := inside_round (F := F) (F' := F') (c := c) (.inr rfl) x l
  inside_bind (inside_bind (inside_bind a fun _ => inside_bind a fun _ => inside_bind a fun _ => inside_bind a fun _ => trivial)
    fun _ => inside_bind b fun _ => trivial) fun _ => inside_bind (inside_asks _) fun _ => inside_bind (inside_asks _) fun _ =>
      inside_bind (inside_asks _) fun _ => inside_bind b fun _ => trivial
end
/-- The state of the static game beside w. -/
abbrev aside (g : (z : Query kem.CT) → z.Ans) (w : Conf F) := down (under F g) (hushed w)
theorem plays_up {p : Graupel.Control.Player (under F g).base (L.t c) (L.n c) α} {S n m v P} (tame : Tame S p n)
    (only : Only Inside (up F (under F g) c p)) (sound : Sound w.log (coresOf w)) (b : Beside c S (n + m) v (aside g w))
    (h : Graupel.Control.Plays (inner (oraOf g)) p v P) : Plays g (up F (under F g) c p) w fun r =>
      Sound r.2.log (coresOf r.2) ∧ ∃ v', Beside c S m v' (aside g r.2) ∧ P (r.1, v') :=
  Sure.and (plays_sound sound) (plays_hushed only (plays_lifted (w := hushed w) sound.seat (plays_carried tame b h)))
variable {y : Given L kem} {C D : Finset (Seat L)} {κ : Keys}
/-- What holds after the first rounds. -/
def Opened' (g : (z : Query kem.CT) → z.Ans) (κ : Keys) (c : L.Place) (t : Task) (I : Finset Attempt) (msg : Bytes) (r : Record × Conf F) : Prop :=
  Sound r.2.log (coresOf r.2) ∧ ∃ name a K log, let G := (under F g).base; let D := dealtBy (Live.named G name) (L.t c) (L.n c) κ a K
    let v : Graupel.Control.Conf G (L.t c) (L.n c) := ⟨log, (signers F G c r.2).state, ()⟩
    Beside c t.signers 128 v (aside g r.2) ∧ (Failed (inner (oraOf g)) D t v ∨
      ∃ view kept, Live.Told G (L.t c) (L.n c) (inner (oraOf g)) (C := ∅) D t I msg r.1 v view kept)
theorem plays_first {n V name z A} (h : Between (κ.table, y.2) C D A n (ringElement κ.ok) V c name w z) (sound : Sound w.log (coresOf w))
    (small : n ≤ 2 ^ 20) (sized : Sized L) (many : L.t c ≤ #t.signers) (good : ∀ i ∈ t.signers, i.val < L.n c ∧ (c, i) ∉ C ∧ (c, i) ∉ D)
    (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) :
    Plays g (lifted F (carried F c (firstRounds F.base _ _ κ.table.pk t I msg))) w (Opened' g κ c t I msg) := by
  obtain ⟨f, low, zero, held⟩ := h.holder.shares
  obtain ⟨b, poly⟩ := low_coefficients low (sized c).1 ((sized c).2.1.trans (sized c).2.2)
  have now' (i) (m : i ∈ t.signers) := h.stand.now (good i m).2.1 (good i m).2.2
  let ring (i : Party) := (w.state (c, i)).1.2.held
  let K (p : Party × Party) : Key := if p.1 ∈ t.signers then ring p.1 p.2 else ring p.2 p.1
  have keys i (m : i ∈ t.signers) : (fun j => K (min i j, max i j)) = ring i := funext fun j => by
    rcases le_or_gt i j with l | l
    · simp only [K, min_eq_left l, max_eq_right l, if_pos m]
    simp only [K, min_eq_right l.le, max_eq_left l.le]
    split_ifs with v; swap; · rfl
    exact (now' i m ▸ now' j v ▸ h.holder.pairs j i (good j v).1 (good i m).1 (good j v).2.1 (good i m).2.1 l.ne :)
  let D := dealtBy (Live.named (under F g).base name) (L.t c) (L.n c) κ b K
  have beside : Beside c t.signers (768 + 128) (D.start (under F g).base ∅) (aside g w) := by
    refine ⟨fun i m => ⟨_, (now' i m ▸ held i (good i m).1 (good i m).2.1 :), ?_, sound.seat _, (sound.table _).trans (congrArg (·.1) h.stand.pub),
      rfl, rfl⟩, fun i m => ⟨by simp [Graupel.Control.Dealt.start, Log.Corrupt], corrupt_down.not.2 (hushed_corrupt (w := w) ▸
        (h.stand.corrupt _).not.2 (good i m).2.2)⟩, fun i _ run => iff_of_false (fun ⟨_, _, _, z⟩ => by simp [Graupel.Control.Dealt.start] at z)
      fun ⟨x, z⟩ => ?_, ⟨by simp [Graupel.Control.Dealt.start], ?_⟩, (congrArg (·.1) h.stand.pub).symm⟩
    · show D.state E _ _ i = Reshare.Control.lowered (ring i) _
      rw [← keys i m, poly (point i), zero]; rfl
    · obtain ⟨k, e, s⟩ := hushed_started.1 (started_down.1 z)
      have := (told_late (h.stand.started _ _ _ s)).1
      split_ifs at e <;> omega
    · have : count (hushed w).log = count w.log := List.countP_map.trans (congrArg (List.countP · _) (funext fun e => by cases e <;> rfl))
      have := h.stand.short
      exact (congrArg (· + _) (count_down _ (hushed w).log)).trans_lt (by omega)
  refine (congrArg (Plays g · w _) (up_first (F' := under F g) _)).mpr <| Sure.mono (plays_up (tame_first ..) (inside_first _) sound beside (Live.plays_first D
    (by simpa using (sized c).1) many (fun j m => ⟨(good j m).1, notMem_empty _⟩) any has)) ?_
  rintro ⟨rec, w'⟩ ⟨sound, v, b', z⟩
  have same j (m : j ∈ t.signers) : (signers F (under F g).base c w').state j = v.state j := by
    obtain ⟨st, hd, e, -⟩ := b'.state j m
    rw [e]; show Option.elim _ _ _ = _; erw [hd]; rfl
  exact ⟨sound, name, b, K, v.log, ⟨fun j m => same j m ▸ b'.state j m, b'.clean, b'.started, b'.short, b'.pub⟩,
    z.imp (fun f => ⟨f.1, fun j m => same j m ▸ f.2 j m⟩) fun ⟨view, kept, z⟩ => ⟨view, kept, z.shape, fun j m => same j m ▸ z.secrets j m,
      fun j m => same j m ▸ z.alive j m, fun j m => same j m ▸ z.run j m, z.values, z.out, z.made⟩⟩
/-- A lucky attempt gives a signature that the verifier accepts. -/
theorem plays_last {x a} (h : Opened' g κ c t I msg (x, w)) (sized : Sized L) (many : L.t c ≤ #t.signers) (good : ∀ i ∈ t.signers, i.val < L.n c)
    (exact : Proof.Two.Up.Setup.Exact (Graupel.setup E (L.t c) (L.n c) ∅) κ.below) (alike : E.Alike)
    (key : κ.table.t = Common.image κ.table.A κ.s) (luck : Lucky (under F g).base (inner (oraOf g)) κ t x (signers F _ c w) a) :
    Plays g (lifted F (carried F c (lastRound F.base _ _ κ.table.pk t x))) w fun r => Sure g (hashes ((fun ok => ∃ a, ok a) <$> each 56 fun a =>
      (r.1 a).elim (pure False) (accepts (fun x => call (Oracle.H x)) 55 κ.table.pk msg))) id := by
  obtain ⟨sound, name, b, K, log, near, failed | ⟨view, kept, told⟩⟩ := h
  · obtain ⟨j, m⟩ : t.signers.Nonempty := card_pos.1 ((sized c).1.trans_le many)
    obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
    obtain ⟨_, run, -⟩ := (live j m).2
    cases run.symm.trans (failed.2 j m).2.1
  obtain ⟨_, sh⟩ := told.shape
  refine (congrArg (Plays g · w _) (up_last (F' := under F g) ..)).mpr <| Sure.mono (plays_up (m := 0) (tame_last ..) (inside_bind (inside_round (.inr rfl) ..) fun _ =>
    inside_asks _) sound near (Sure.and (Live.plays_last' told (by simpa using (sized c).1) (sized c).2.2 many
      (fun j m => ⟨good j m, notMem_empty _⟩) exact alike key luck) (sure_of_leaves (Leaves.serve (B := fun v => Log.pub v.log = κ.table) _
        (fun x v u => ?_) _ _ sh.pub)))) fun _ ⟨_, _, _, z, pub⟩ => Sure.via (fun _ => rfl) ?_
  · rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · exact fun _ => u
    rotate_right; · exact x.elim
    all_goals rw [Model.answer]; split_ifs
    exacts [skip fun _ => skip fun _ => u, u, u, u]
  · rwa [Live.delivered, pub] at z

/-! ## Luck, with the noise of the random oracle -/
set_option maxRecDepth 100000 in
theorem sure_luckyAt (x a) : Sure g (luckyAt F κ x a t c w) (· ↔ Lucky (under F g).base (inner (oraOf g)) κ t x (signers F _ c w) a) := by
  have read (u : Use) : ∃ v : Party → u.Coins, Sure g (each 128 fun j => noise F κ x a ((signers F F.base c w).state j) j u) (· = v) ∧
      ∀ j tk rid view live k v', let s : State E := (signers F F.base c w).state j; s.run 1 = .told tk rid view live → live a = some k →
        x.values a = some v' → v j = prfOf g (s.secrets.keys j) (.base (.coins j k.1.string u (place F κ x a view k.1.block k.2.2 v' u))) := by
    have one (j) : ∃ v, Sure g (noise F κ x a ((signers F F.base c w).state j) j u) (· = v) ∧ ∀ tk rid view live k v',
        let s : State E := (signers F F.base c w).state j; s.run 1 = .told tk rid view live → live a = some k → x.values a = some v' →
          v = prfOf g (s.secrets.keys j) (.base (.coins j k.1.string u (place F κ x a view k.1.block k.2.2 v' u))) := by
      unfold noise
      split
      next _ _ view live v' e e' =>
        cases l : live a <;> refine ⟨_, rfl, fun _ _ _ _ _ _ r k v => ?_⟩ <;> cases e.symm.trans r <;> cases l.symm.trans k
        cases e'.symm.trans v; rfl
      next no => exact ⟨_, rfl, fun _ _ _ _ _ _ r _ v => (no _ _ _ _ _ r v).elim⟩
    choose v h using one
    exact ⟨v, sure_each_eq fun j => (h j).1, fun j => (h j).2⟩
  obtain ⟨_, r₁, e₁⟩ := read .narrowNoise; obtain ⟨_, r₂, e₂⟩ := read .valueNoise
  obtain ⟨_, r₃, e₃⟩ := read .lockNoise; obtain ⟨_, r₄, e₄⟩ := read .responseNoise
  refine r₁.next (r₂.next (r₃.next (r₄.next (Sure.via (g := inner (oraOf g)) (fun _ => rfl) ((Live.sure_lucky ..).mono fun _ u => u.trans ?_)))))
  refine exists_congr fun y => and_congr_right fun _ => exists_congr fun v' => and_congr_right fun value => exists₃_congr fun kept α view =>
    and_congr_right fun live => and_congr_right fun _ => ?_
  have fix {u : Use} {v : Party → u.Coins} (e : ∀ j tk rid view live k v', let s : State E := (signers F F.base c w).state j
      s.run 1 = .told tk rid view live → live a = some k → x.values a = some v' →
        v j = prfOf g (s.secrets.keys j) (.base (.coins j k.1.string u (place F κ x a view k.1.block k.2.2 v' u)))) (j) (m : j ∈ t.signers) :
      v j = prfOf g (((signers F F.base c w).state j : State E).secrets.keys j) (.base (.coins j (kept j).string u
        (place F κ x a view (E.eval κ.table α) y.2.2.2 v' u))) :=
    let ⟨b, _, r, k⟩ := live j m; (e j _ _ _ _ _ _ r k value).trans (by rw [show (kept j).block = _ from b]; rfl)
  refine and_congr (and_congr ?_ (and_congr (forall₂_congr fun _ _ => ?_) (forall_congr' fun _ => ?_))) (and_congr_right fun _ => and_congr_left fun _ => ?_)
  · exact iff_of_eq (congrArg (|·| ≤ _) (sum_congr rfl fun j m => congrArg (fun v : Use.Coins .valueNoise => Live.added _ _ _ _ (v _)) (fix e₂ j m)))
  · exact iff_of_eq (congrArg (|·| ≤ _) (sum_congr rfl fun j m => congrArg (fun v : Use.Coins .lockNoise => Live.added _ _ _ _ (v _)) (fix e₃ j m)))
  · exact iff_of_eq (congrArg (|·| ≤ _) (sum_congr rfl fun j m => congrArg (fun v : Use.Coins .responseNoise => Live.added _ _ _ _ (v _)) (fix e₄ j m)))
  · refine iff_of_eq (congrArg (fun v : Vec 6 Fq => size (centred (v + scale y.2.2.2 (modq κ.s.2) - _)) ≤ 228000) (sum_congr rfl fun j m => ?_))
    unfold Live.Scene.narrow
    exact congrArg modq (funext fun i => congrArg (fun v : Use.Coins .narrowNoise => smudge _ _ _ _ (v i)) (fix e₁ j m))
end Graupel.Reshare.Moves.Control
