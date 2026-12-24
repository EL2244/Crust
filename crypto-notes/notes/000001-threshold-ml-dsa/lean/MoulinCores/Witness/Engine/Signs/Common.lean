import MoulinCores.Witness.Engine.Signs.BatchTurns
import MoulinCores.Witness.Signs

/-! # Signing runs on the engine as specified: the set-up, the key and the choice of functions -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Specified.Witness (typed values parties')
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {c : p.Crew} {B : Type} {RB : B → Type}
  {write : ℕ → (F.setting ∅ C').Msg → F.Str} {wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {key : Key} {α : Type}

section Ports
variable {Q Z β σ : Type} {A : Q → Type} {Y : Z → Type} {E : Ports F ∅ C' Q A Z β Y} {h : (z : Q) → σ → PMF (A z × σ)}
/-- The sampler serves at starts alone. -/
theorem stepWith_eq (x : Bytes ⊕ F.Turn Z) (hx : ∀ j o, x ≠ .inr (.start j o)) : stepWith ν N H T E h key x = stepOn N H T E h key x := by
  rcases x with z | z | _ | _ | ⟨j, o⟩ | _ | _ | _ | _ <;> first | rfl | exact absurd rfl (hx j o)
theorem late_eq (P : Wire.Player F.rings α) (s) :
    lawWith (stepWith ν N H T E h key) (P.via (lateOn β Y)) s = lawWith (stepOn N H T E h key) (P.via (lateOn β Y)) s := by
  rw [lawWith_via, lawWith_via]
  congr 1
  funext x s
  rcases x with z | z | ⟨x, _, m⟩ <;> simp only [lateOn, askOn, lawWith_call] <;> rfl
end Ports

/-- A key, a hash and its challenge for the point. -/
theorem exists_key : ∃ key ∈ (ideal Stock.key).support, ∃ o : Out, (size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1) ∧ Admitted (sampleInBall o) := by
  obtain ⟨key, hkey, gk⟩ : ∃ key ∈ (ideal Stock.key).support, GoodKey key := by
    by_contra z
    have := Witness.goodKeys
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o ho h => z ⟨o, ho, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  obtain ⟨o, -, ho⟩ := Witness.admitted
  exact ⟨key, hkey, o, gk.2, ho⟩

/-- Three names and one function serve the three batches. -/
theorem chosen (ch : Chooses) {z d a₀ τ run val} (fit : Fits K X c write wrap lead back z N d a₀ τ run) (sd : Seeded K val) (g : F.Dg)
    (a : Program → F.Sources × F.Values) : ∃ (rid : Fin 3 ↪ F.Dg) (h : (z : K.hash.Raw) → K.hash.Ans z), Serves K X c .kits g (rid 0) (a .kits) h val ∧
      Serves K X c .nonces (rid 0) (rid 1) (a .nonces) h val ∧ Serves K X c .attempts (rid 1) (rid 2) (a .attempts) h val := by
  obtain ⟨rid, all⟩ := ch p F C' K X z val fit.joined fit.ok fit.nodes fit.apart fit.onto sd
  have most : 0 < F.most := fit.room.1 ▸ a₀.2
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := all ![order c .kits g fun _ => g, order c .nonces (rid 0) fun _ => rid 0, order c .attempts (rid 1) fun _ => rid 1]
    (Sum.elim (fun o => match o.program with | .kits => rid 0 | .nonces => rid 1 | .attempts => rid 2) fun _ => g)
    (fun i U => if U = C' then ![a .kits, a .nonces, a .attempts] i else (default, 0)) fun i => by fin_cases i <;> exact most
  exact ⟨rid, h, ⟨fun _ => h₁ _, h₂, h₃ 0, h₄ 0⟩, ⟨fun _ => h₁ _, h₂, h₃ 1, h₄ 1⟩, fun _ => h₁ _, h₂, h₃ 2, h₄ 2⟩

variable {chance : Prog (K.Port B) (Port.Ans RB) Prop → ℝ} {pre : Prog B RB Unit} {run : K.setup.H → K.setup.Id} {h : (z : K.hash.Raw) → K.hash.Ans z}
  {val : K.streams.short.Streams} (Z : Hosted K X chance pre run h val) {ps : (z : K.Post B) → Prog (K.Port B) (Port.Ans RB) (z.port.Ans RB)}
/-- The state of the honest parties after the admissions. -/
abbrev Hosted.start : (F.setting ∅ C').Real := { Real.first Z.idle with known := some fun _ => Z.idle }
theorem Hosted.inv : SeedEngine.Keyed.Proof.Inv X.profile Z.start ∧ Z.start.known.isSome :=
  ⟨(SeedEngine.Keyed.Proof.Inv.first Z.idle).dressed Z.idle fun _ => rfl, rfl⟩
theorem law_posts {σ : Type} {host : (c : K.Port B) → σ → PMF (c.Ans RB × σ)} (hp : Passing K ps) (q : Prog (K.Post B) (fun z => z.port.Ans RB) α)
    (hq : q.Calls Post.reads 0) (s u) : lawWith (stepWith ν N H T (portsWith K ps) host key) (q.via fun z => act K (.inr (.engine z))) (s, u) =
      (lawWith host (q.via fun z : K.Post B => call (R := Port.Ans RB) z.port) u).map fun r => (r.1, s, r.2) := by
  induction q generalizing u with
  | ret a => exact (PMF.pure_map (fun r : α × σ => (r.1, s, r.2)) (a, u)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (hq b) u)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    have z₀ : z.reads = false := by have := hq.1; revert this; cases z.reads <;> simp
    have e : lawWith (stepWith ν N H T (portsWith K ps) host key) (act K (.inr (.engine z))) (s, u) = (host z.port u).map fun r => (r.1, s, r.2) := by
      rw [act, askOn, lawWith_call, stepWith_eq _ (fun _ _ e => by cases e), stepOn_engine, show (portsWith K ps).pass z = _ from hp z z₀, lawWith_call]
    refine (lawWith_seq (p := act K (.inr (.engine z))) ..).trans ?_
    rw [e, PMF.bind_map]
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hq.2 r.1) r.2)
/-- The set-up and the admissions can end. -/
theorem setUp_ends (hp : Passing K ps) (s) : ((), s, Z.at' Z.start) ∈ (lawWith (stepWith ν N H T (portsWith K ps) Z.host key) (setUp K pre run) (s, Z.first)).support := by
  rw [setUp, law_posts hp]
  · exact (PMF.mem_support_map_iff ..).2 ⟨_, Z.opens, rfl⟩
  · refine .bind (a := 0) (b := 0) (Specified.Witness.via_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) fun _ => ?_
    induction (univ : Finset p.Party).toList with
    | nil => trivial
    | cons j l ih => exact .bind (a := 0) (b := 0) ⟨le_rfl, fun _ => trivial⟩ fun _ => ih
/-- A list of stores. -/
theorem law_stores {ι : Type} (k : ι → Sort') (i : (n : ι) → F.Las (k n)) (v : (n : ι) → (F.kind (k n)).P) (y : (n : ι) → p.Party → (F.kind (k n)).P) (l : List ι)
    (x : (F.setting ∅ C').Real) (hx : SeedEngine.Keyed.Proof.Inv X.profile x ∧ x.known.isSome) :
    lawWith Z.host (l.forM fun n => K.run (.store (k n) (i n) (v n) (y n))) (Z.at' x) =
      .pure ((), Z.at' { x with store := l.foldl (fun t n => t.put (k n) (i n) (v n) (y n)) x.store }) := by
  induction l generalizing x with
  | nil => rfl
  | cons n l ih =>
    have e := Z.acts (.store (k n) (i n) (v n) (y n)) x hx
    rw [show parties' X.profile K.intake h val Z.beside (.store (k n) (i n) (v n) (y n)) x = .pure ((), { x with store := x.store.put (k n) (i n) (v n) (y n) }) from rfl,
      PMF.pure_map] at e
    refine (lawWith_seq ..).trans ?_
    erw [e, PMF.pure_bind]
    exact ih _ ⟨{ hx.1 with }, hx.2⟩
theorem stock_key (bare : F.tagged = false) : Stock key (keyStore F C' key) := by
  refine ⟨⟨⟨fun i => rfl, funext fun k => funext fun l => ?_⟩, fun t => by simp [bare] at t⟩, fun k l v y e => ?_⟩
  · cases k with
    | short n => simp only [Store.at, keyStore, lasOf, handOf]; split_ifs <;> rfl
    | low | high => rfl
    | _ => exact l.elim
  · cases k with
    | short n =>
      simp only [keyStore] at e
      split_ifs at e
      cases e
      exact ⟨⟨_, rfl⟩, shares_fill _ _⟩
    | low | high => cases e
    | _ => exact l.elim
/-- The move for the key. -/
theorem key_step (ht : KeyTest key.2.1) : stepWith ν N H T (portsWith K ps) Z.host key (.inr (.key default 0)) ({}, Z.at' Z.start) =
    .pure (some key.pub, { desk := { book := { key := some key.pub, keyed := True } } }, Z.at' { Z.start with store := keyStore F C' key }) := by
  let v (i : F.Position × Entry) := F.short.alg (key.2.1 i.2)
  let y (i : F.Position × Entry) := F.short.pts.fill (F.short.slot i.1) C'.1 (v i) 0
  let I (t : (F.setting ∅ C').Store) := (∀ k, k ≠ .short ⟨16, by omega⟩ → ∀ i, t k i = none) ∧
    ∀ i, t (.short ⟨16, by omega⟩) i = none ∨ t (.short ⟨16, by omega⟩) i = some (v i, y i)
  have put (l : List (F.Position × Entry)) (t : (F.setting ∅ C').Store) (h : I t) :
      let t' := l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) t
      I t' ∧ ∀ i, (i ∈ l ∨ (t (.short ⟨16, by omega⟩) i).isSome) → (t' (.short ⟨16, by omega⟩) i).isSome := by
    induction l generalizing t with
    | nil => exact ⟨h, fun i hi => hi.resolve_left List.not_mem_nil⟩
    | cons i l ih =>
      have ap := put_apply t (.short ⟨16, by omega⟩) i (v i) (y i) ⟨_, rfl⟩ (shares_fill _ _)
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
  have eq : univ.toList.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) Z.start.store = keyStore F C' key := by
    have := put univ.toList Z.start.store ⟨fun _ _ _ => rfl, fun _ => .inl rfl⟩
    funext k i
    cases k with
    | short n =>
      obtain ⟨n, hn⟩ := n
      by_cases e : n = 16
      · subst e
        rcases this.1.2 i with x | x
        · have := this.2 i (.inl (mem_toList.2 (mem_univ i))); rw [x] at this; cases this
        · exact x
      · exact (this.1.1 (.short ⟨n, hn⟩) (fun x => e (by cases x; rfl)) i).trans (if_neg e).symm
    | low => exact this.1.1 .low nofun i
    | high => exact this.1.1 .high nofun i
    | _ => exact i.elim
  rw [stepWith_eq _ (fun _ _ e => by cases e), stepOn_turn, turn, if_neg not_false]
  simp only [if_pos ht, Option.isSome_some, if_true, plainOn_bind]
  rw [lawWith_seq, show plainOn H T (univ.toList.forM fun i => port _) =
    univ.toList.forM fun i => K.run (B := B) (RB := RB) (.store (.short ⟨16, by omega⟩) i (v i) (y i)) from ?_]
  · erw [law_stores Z (fun _ => .short ⟨16, by omega⟩) (fun i => i) v y _ _ Z.inv, eq, PMF.pure_bind]; exact PMF.pure_map ..
  · induction (univ : Finset (F.Position × Entry)).toList with
    | nil => rfl
    | cons i l ih => erw [plainOn_bind, plainOn_port]; exact congrArg _ (funext fun _ => ih)
theorem waiting_first {st} : Waiting X c key st 0 { desk := { book := { key := some key.pub, keyed := True } } } { Z.start with store := st } :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨{ Z.inv.1 with }, rfl⟩, rfl⟩

section Rooms
variable {st : (F.setting ∅ C').Store} {g : F.Dg} {rid : Fin 3 ↪ F.Dg} {a a' : F.Sources × F.Values} {a₀ : F.Index} {y : p.Party → Pair} {s₀ s₁ s₂ : F.Home ∅ C'} {o₀ o₁ x₁ x₂}
  (most : 0 < F.most) (q : s₀.orders = [] ∧ s₀.desk.book.tries = 0 ∧ s₀.desk.book.requests = [] ∧ s₀.batch = fun _ => none)
include most q
theorem room_kits : Room c .kits 0 g (rid 0) N s₀ :=
  ⟨by simp [q.1], by simp [q.2.1], fun _ _ y h => (nomatch ((carries_of most).1 h).1), by rw [q.2.2.2]⟩
variable (h₀ : Shut X c key st .kits 0 g (rid 0) a a₀ y s₀ o₀ s₁ x₁)
include h₀
theorem room_nonces : Room c .nonces 1 (rid 0) (rid 1) N s₁ := by
  obtain ⟨_, os⟩ := h₀.kept.2.2.2
  exact ⟨by rw [os]; simp [Honest.order, q.1], by rw [h₀.took.2.1]; simp [q.2.1], fun _ _ y h => (nomatch ((carries_of most).1 h).1),
    by rw [h₀.kept.2.2.1, update_of_ne (rid.injective.ne (by decide)), q.2.2.2]⟩
theorem room_attempts (hN : 1 ≤ N.tries) (h₁ : Shut X c key st .nonces 1 (rid 0) (rid 1) a' a₀ y s₁ o₁ s₂ x₂) :
    s₂.batch (rid 1) = some 1 ∧ Room c .attempts 2 (rid 1) (rid 2) N s₂ := by
  obtain ⟨_, os₀⟩ := h₀.kept.2.2.2
  obtain ⟨_, os₁⟩ := h₁.kept.2.2.2
  have b₁ : s₂.batch (rid 1) = some 1 := by rw [h₁.kept.2.2.1, update_self]
  refine ⟨b₁, by rw [os₁, os₀]; simp [Honest.order, q.1], by rw [h₁.took.2.1, h₀.took.2.1]; simpa [q.2.1] using hN, fun j hj y h => ?_,
    by rw [h₁.kept.2.2.1, update_of_ne (rid.injective.ne (by decide)), h₀.kept.2.2.1, update_of_ne (rid.injective.ne (by decide)), q.2.2.2]⟩
  obtain rfl := ((carries_of most).1 h).2
  rw [b₁, Option.getD_some]
  refine ⟨⟨(congrArg (·.held (.nonce (1, 0))) (h₁.took.2.2.2 j hj)).trans ?_, _, by rw [h₁.took.1, h₀.took.1, q.2.2.1]; rfl, rfl, nofun⟩, Nat.one_lt_two⟩
  simp [loc, Book.pass, new_nonce, show (reqOf F c .nonces _).program = .nonces from rfl]
end Rooms

/-- **The three batches of the second kind.** Functions and a host exist under which the memory gets ready, with one last digest for each batch, for values on which all
tests pass. -/
theorem prepared (ch : Chooses) (parts : Parts) (point : Point) {z d a₀ τ msg} (fit : Fits K X c write wrap lead back z N d a₀ τ run) (bare : F.tagged = false)
    (ground : Grounded K X chance pre run) (g : F.Dg) (gk : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) : ∃ h val, ∃ Z : Hosted K X chance pre run h val, ∀ ps T, Passing K ps →
    Meet false (lawWith (stepWith d.draw N H T (portsWith K ps) Z.host key) (prepare K X c write wrap lead back g)
      ({ desk := { book := { key := some key.pub, keyed := True } } }, Z.at' { Z.start with store := keyStore F C' key })) fun r => ∃ x V hd, r.2.2 = Z.at' x ∧
      ReadyAt c key 2 none hd r.2.1 V (leadOf a₀ r.1) ∧ Pass H key msg V ∧
      ∃ dg : ℕ → F.Dg, ∀ j ∈ p.signers c, ∀ n < 3, (r.2.1.results j n).map (·.digest) = some (dg n) := by
  obtain ⟨val, sd, hosts⟩ := ground
  obtain ⟨a, -, pt⟩ := point p F C' X c N d z.k H key msg a₀ fit.serve fit.joined fit.room.1 fit.wide gk.1 gk.2.1 gk.2.2 hc
  obtain ⟨rid, h, v₀, v₁, v₂⟩ := chosen ch fit sd g a
  obtain ⟨Z⟩ := hosts h
  refine ⟨h, val, Z, fun ps T hp => ?_⟩
  have most : 0 < F.most := fit.room.1 ▸ a₀.2
  have part (k n g rid a) (v : Serves K X c k g rid a h val) := parts p F C' K X c B RB write wrap lead back chance pre run h val Z ps d.draw N H T key _ k n g rid a a₀ _
    hp fit.joined fit.room.1 (fit.salts k g) fit.strings fit.back (stock_key bare) v
  have w₀ := waiting_first (c := c) (key := key) (st := keyStore F C' key) Z
  generalize hs : ({ desk := { book := { key := some key.pub, keyed := True } } } : F.Home ∅ C') = s₀ at w₀ ⊢
  have q : s₀.orders = [] ∧ s₀.desk.book.tries = 0 ∧ s₀.desk.book.requests = [] ∧ s₀.batch = fun _ => none := by subst hs; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, p₀⟩ := part _ 0 _ _ _ v₀
  refine (((p₀ _ _ w₀ (room_kits most q)).2 0 nofun).2.2.2).seq fun ⟨o₀, s₁, _⟩ ⟨x₁, e₁, h₀⟩ => ?_
  dsimp only at e₁ h₀ ⊢
  subst e₁
  obtain ⟨_, p₁⟩ := part _ 1 _ _ _ v₁
  rw [h₀.kept.2.1]
  refine (((p₁ _ _ h₀.before (room_nonces most q h₀)).2 0 nofun).2.2.2).seq fun ⟨o₁, s₂, _⟩ ⟨x₂, e₂, h₁⟩ => ?_
  dsimp only at e₂ h₁ ⊢
  subst e₂
  obtain ⟨bare', p₂⟩ := part _ 2 _ _ _ v₂
  obtain ⟨b₁, r₂⟩ := room_attempts most q h₀ fit.room.2.1 h₁
  obtain ⟨y₀, hy, last⟩ := pt _ g rid 0 s₀ s₁ s₂ o₀ o₁ x₁ x₂ q.2.2.1 q.2.2.2 h₀ h₁ bare'
  rw [h₁.kept.2.1]
  refine .fmap ((((p₂ _ _ h₁.before r₂).2 y₀ fun _ => by rw [b₁]; exact hy).2.2.2).mono fun ⟨o₂, s₃, _⟩ _ ⟨x₃, e₃, h₂⟩ => ?_)
  obtain ⟨V, hd, rd, ps, -⟩ := last o₂ s₃ x₃ h₂
  refine ⟨x₃, V, hd, e₃, rd, ps, fun n => if h : n < 3 then rid ⟨n, h⟩ else g, fun j hj n hn => ?_⟩
  have sub := (fit.joined.frame.roles c).1 hj
  obtain ⟨_, _, _, u₀, -, t₀⟩ := h₀.run
  obtain ⟨_, _, _, u₁, -, t₁⟩ := h₁.run
  obtain ⟨_, _, _, u₂, -, t₂⟩ := h₂.run
  interval_cases n
  · rw [h₂.kept.1 j 0 (by decide), h₁.kept.1 j 0 (by decide), (t₀ j hj).1]; exact congrArg some (u₀.results j sub).1
  · rw [h₂.kept.1 j 1 (by decide), (t₁ j hj).1]; exact congrArg some (u₁.results j sub).1
  · rw [(t₂ j hj).1]; exact congrArg some (u₂.results j sub).1

end MoulinCores.Run.Signs
