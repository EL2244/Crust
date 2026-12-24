import Refine.Stateless.Witness.Skip
/-!
# A fact under two directed MACs, and a corrupt evaluator

After the session for nonce 0, party 3, which took no part in it, starts as an evaluator on the MACs that the reports of parties
1 and 2 direct to it, and no forgery is noted. With another MAC in the place of the first, it refuses (Directed). With party 2
corrupt, the honest E₁ takes the message of step 6 that party 2 makes from a piece that it holds, its key tags and the tags that
the session gave it, and refuses each other tag (Insider). Steps 8 and 9 are not played against a corrupt evaluator.
-/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Code Classical Function Finset
open _root_.Nunatak (cOf)
open Refine.Nunatak (H)
open nunatak_stateless

/-- The request Start for attempt 0 of nonce 0, with the parties 1, 3 and 2 as D, E₁ and E₂, and the fact f. -/
def thirdBytes (msg f : Bytes) : Bytes :=
  let s := [1, 0, 1, 3, 2] ++ (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 0))))
  List.replicate 32 0 ++ 0 :: (le 4 s.length ++ (s ++ (le 4 1 ++ f)))
/-- The MAC that a report on a rounding directs to party 3. -/
def macIn (r : Bytes) : Bytes := (r.drop 613).take 32
/-- The session in which party 3 is given the rounding with x and the MAC of party 2, and party 2 its own cookie. -/
def bring (msg : Bytes) (y : Said (List (Vec 5 (ZMod 8)) × List Bytes)) (x : Bytes) : Move :=
  .attempts (slice (thirdBytes msg (((reportsIn y)[0]!).take 485 ++ (1 : Fin 256) :: (x ++ macIn (reportsIn y)[1]!))))
    (slice (thirdBytes msg (cookieIn (reportsIn y)[1]!))) 0
def bringer (msg : Bytes) : Prog Move Move.Reply Unit :=
  .ask (.nonces (slice (startBytes false msg []))) fun y => .ask (bring msg y (macIn (reportsIn y)[0]!)) fun _ => .ret ()

/-- **A party starts on two reports**, with party 0 corrupt and the pair keys of the game, and on no other first MAC. -/
def Directed : Prop := Words64 → ∀ (C : Outside) M (D : Live) (msg : Bytes) named d, Fair M D → D.K.Z = seals M 0 named d →
  msg.length ≤ 2 ^ 16 → let host := @host 0 (C.X (oracles M D.F D.κ)) (some D)
  ∃ y st, host (.nonces (slice (startBytes false msg []))) ⟨[], ∅, false⟩ = pure (y, st) ∧
    (∃ w st', host (bring msg y (macIn (reportsIn y)[0]!)) st = pure (some (.ok w), st')) ∧
    (∃ N b, relayed 0 D.toDealt (bringer msg) = pure (((), N), b) ∧ N.forged = false) ∧
    ∀ x, x.length = 32 → x ≠ macIn (reportsIn y)[0]! → ∃ st', host (bring msg y x) st = pure (some (.error .Fact), st')
/-- The premises of Directed on the dealt values hold together, for each MAC. -/
def Sealed : Prop := ∀ mac, ∃ M D named d, M.mac = mac ∧ Fair M D ∧ D.K.Z = seals M 0 named d
/-- **The honest E₁ answers a corrupt E₂** that sends its true values and tag, and refuses each other tag. -/
def Insider : Prop := Words64 → ∀ (C : Outside) M (D : Live) (msg : Bytes), Fair M D → msg.length ≤ 2 ^ 16 →
  let host := @host 2 (C.X (oracles M D.F D.κ)) (some D)
  let mu := muOf H (.of D.K.a D.K.t) msg
  ∃ y st w₁ τ st', host (.nonces (slice (startBytes false msg []))) ⟨[], ∅, false⟩ = pure (y, st) ∧
    host (attemptOn msg (cookieIn (reportsIn y)[0]!) (cookieIn (reportsIn y)[0]!)) st = pure (some (.ok [(w₁, τ)]), st') ∧
    let v := partOf D.K.a.2 D.K.piece D.F mu (cOf H mu w₁) 1 (0, 0)
    let tag := (lows.map fun p => τ p + ∑ k, (cOf H mu w₁ k : Fq) • D.K.U 2 1 0 p k).sum
    (∃ m st'', host (.step7 0 (slice (claimBytes lows v tag))) st' = pure (some (.ok m), st'')) ∧
    ∀ x ≠ tag, ∃ st'', host (.step7 0 (slice (claimBytes lows v x))) st' = pure (some (.error .Tag), st'')

/-! ## The requests -/

def third (msg : Bytes) : Listing := ⟨true, 0, 1, 3, 2, msg, [(0, 0)]⟩
theorem third_valid (msg : Bytes) : (third msg).Valid := by
  simp [Listing.Valid, third]
  intro ν; exact (List.length_filter_le _ _).trans (by simp)
theorem started_third {msg f : Bytes} (h : msg.length ≤ 2 ^ 16) (hf : f.length ≤ 1000) {o} (e : readOffered.run f = some (o, [])) :
    started true (slice (thirdBytes msg f)) = some (third msg, [o]) := by
  have session (y) : let s := [1, 0, 1, 3, 2] ++ (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 0))))
      readSession.run (le 4 s.length ++ (s ++ y)) = some (third msg, y) := by
    intro s
    have l : s.length = msg.length + 21 := by simp [s]; omega
    have e : readListing.run s = some (third msg, []) := by
      have item : (do pure (← word, ← word) : Reader (ℕ × ℕ)).run (le 4 0 ++ le 4 0) = some ((0, 0), []) := by
        rw [run_ok (word_run (by norm_num) _), ← List.append_nil (le 4 0), run_ok (word_run (by norm_num) _)]; rfl
      rw [readListing, show s = 1 :: 0 :: 1 :: 3 :: 2 :: (le 4 msg.length ++ (msg ++ (le 4 1 ++ (le 4 0 ++ le 4 0)))) from rfl,
        run_ok (byte_run _ _), if_neg (by decide), run_ok (byte_run _ _), run_ok (byte_run _ _), run_ok (byte_run _ _),
        run_ok (byte_run _ _), run_ok (string_run _ _ h (by omega)), run_ok (times_one (by norm_num) item)]
      rfl
    rw [readSession, run_ok (string_run _ _ (by omega) (by omega)), Stateless.whole, e]; rfl
  have e : readAsked (thirdBytes msg f) = some (.start (third msg) [o]) := by
    rw [readAsked, Stateless.whole, thirdBytes, run_ok (take_run _ _ List.length_replicate), run_ok (byte_run _ _)]
    show Option.bind ((readSession >>= _).run _) _ = _
    rw [run_ok (session _), run_ok (times_one (cap := 5120) (by norm_num) e)]; rfl
  rw [started, slice_val (by simp [thirdBytes]; omega), e]; exact if_pos rfl
theorem rounding_length (g : Vec 5 (ZMod 8)) : (Told.rounding 0 g).bytes.length = 485 := by simp [Told.bytes, bitPack_length]
theorem pair_run (g : Vec 5 (ZMod 8)) {x y : Bytes} (hx : x.length = 32) (hy : y.length = 32) :
    readOffered.run ((Told.rounding 0 g).bytes ++ 1 :: (x ++ y)) = some (⟨.rounding 0 g, .inr (x, y)⟩, []) := by
  have told (z) : readTold.run ((Told.rounding 0 g).bytes ++ z) = some (.rounding 0 g, z) := by
    rw [readTold, Told.bytes, List.cons_append, List.append_assoc, run_ok (byte_run _ _), run_ok (word_run (by norm_num) _)]
    refine (map_run _ (take_run _ _ (by rw [bitPack_length]))).trans ?_
    congr 3; funext i
    have := Nunatak.bitsAt_pack (b := 3) [] [] (fun i => (g i).val) 0 rfl (fun i => ZMod.val_lt _) (by norm_num) i
    simp only [List.nil_append, List.append_nil] at this
    rw [this, ZMod.natCast_zmod_val]
  rw [readOffered, run_ok (told _), run_ok (byte_run _ _)]
  refine (run_ok (take_run x y hx)).trans ?_
  exact run_ok (by simpa using take_run y [] hy)
theorem macIn_report (Z : Seals) (mu : Bytes) {e : ℕ} (he : e = 1 ∨ e = 2) (g : Vec 5 (ZMod 8)) :
    macIn (Z.report mu e (.rounding 0 g)) = Z.directed mu e e 3 (.rounding 0 g) := by
  have l (x) : (Z.directed mu e e x (.rounding 0 g)).length = 32 := by simp [Seals.directed]
  have k : Z.report mu e (.rounding 0 g) = ((Told.rounding 0 g).bytes ++ Z.cookieOf mu e (.rounding 0 g) ++
      (List.range 3).flatMap fun x => if x = e then List.replicate 32 0 else Z.directed mu e e x (.rounding 0 g)) ++
      Z.directed mu e e 3 (.rounding 0 g) := by
    rw [Seals.report, List.range_succ, List.flatMap_append, List.flatMap_singleton, if_neg (by omega), List.append_assoc _ _ (Z.directed ..)]
  rw [macIn, k, List.drop_left' (by
    rcases he with rfl | rfl <;> simp [rounding_length, Seals.cookieOf, List.range_succ, l]), List.take_of_length_le (l 3).le]
theorem take_report (Z : Seals) (mu : Bytes) (e : ℕ) (g : Vec 5 (ZMod 8)) :
    (Z.report mu e (.rounding 0 g)).take 485 = (Told.rounding 0 g).bytes := by
  rw [Seals.report, List.append_assoc, List.take_left' (rounding_length g)]
theorem directed_at (M : Names) (J named d mu) {o e : ℕ} (f) (h : o ≠ e) :
    (seals M J named d).directed mu o o e f = (seals M J named d).directed mu e o e f := by
  have : (seals M J named d).pair o e = (seals M J named d).pair e o := by
    simp only [seals]; by_cases a : o = J <;> by_cases b : e = J <;> simp [a, b, min_comm, max_comm]
  simp only [Seals.directed, if_true, if_neg h.symm, this]

theorem directed (ev : Evaluates) : Directed := by
  rintro W C M ⟨⟨⟨a, t, key, seed, rules, U, Z, marks⟩, s, F, κ⟩, stored⟩ msg named d ⟨⟨hA, ht, s₁, s₂, sum⟩, ⟨hM, e₁, e₂, kd, hm⟩, ⟨e₃, e₄⟩, hk⟩
    hZ h
  dsimp only at hA ht s₁ s₂ sum e₁ e₂ kd hm e₃ e₄ hk hZ ⊢
  subst ht e₁ e₂ e₃ e₄
  letI := C.X (oracles M F κ)
  obtain ⟨RD, ev⟩ := ev W
  have ST (e) := (ev (oracles M F κ) _ e _ (C.runs _) hm (hk e)).1
  let n : Named := ⟨key, F, κ⟩
  let mu := muOf H (.of a (image a.2 s)) msg
  have T : Truth s 0 n key F κ := ⟨fun _ _ => rfl, sum, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ => rfl⟩
  have I₀ : Code.Inv a s 0 M Z key F κ ⟨[], ∅, false⟩ ⟨[], 0, [], false⟩ ⟨∅, ∅, ∅⟩ :=
    ⟨.nil, rfl, by simp, fun _ _ _ h => absurd h List.not_mem_nil⟩
  have step := @both a s 0 n M Z key F κ _ hM kd T RD stored ST
  obtain ⟨N₁, b₁, r₁, f₁, p₁, m₁, m₂, -⟩ := relay_nonces (J := 0) (a := a) (s := s) (n := n) (Z := Z) (key := key) (F := F) (κ := κ)
    (N := ⟨[], 0, [], false⟩) (b := ⟨∅, ∅, ∅⟩) h (by decide) (by decide)
  obtain ⟨st₁, H₁, J₁, k₁, I₁⟩ := step _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩ I₀ (joint_alive trivial _ (_, _) r₁) f₁
  let g := (truthAt a s key F κ mu).g 0
  let f := Told.rounding 0 g
  let y : Said (List (Vec 5 (ZMod 8)) × List Bytes) := some (.ok ([g], [Z.report mu 1 f, Z.report mu 2 f]))
  have l (o e) : (Z.directed mu o o e f).length = 32 := by simp [Seals.directed]
  have vl := third_valid msg
  have move (x) (hx : x.length = 32) : semB a s 0 key F κ (answer a (image a.2 s) 0 n Z (bring msg y x)) N₁ b₁ =
      semB a s 0 key F κ (takes a (image a.2 s) 0 Z (third msg) 3 [⟨f, .inr (x, Z.directed mu 2 2 3 f)⟩] >>= fun _ =>
        takes a (image a.2 s) 0 Z (third msg) 2 [⟨f, .inl (Z.cookieOf mu 2 f)⟩] >>= fun _ =>
        need none (ask (.attempts (third msg).model)) >>= fun shown =>
        (modify fun N => { N with passed := N.passed ++ [⟨third msg, 0, fun i => ((shown i).getD 0).1⟩] } : Run PUnit) >>=
        fun _ => pure ((third msg).listed.map fun i => (shown i).getD 0)) N₁ b₁ := by
    show semB _ _ _ _ _ _ (answer _ _ _ _ _ (.attempts (slice (thirdBytes msg ((Z.report mu 1 f).take 485 ++ 1 ::
      (x ++ macIn (Z.report mu 2 f))))) (slice (thirdBytes msg (cookieIn (Z.report mu 2 f)))) 0)) _ _ = _
    rw [take_report, macIn_report _ _ (.inr rfl), cookieIn_report]
    exact relay_started (started_third h (by simp [rounding_length, hx, l, f]) (pair_run g hx (l 2 3)))
      (started_third h (by simp [rounding_length, Seals.cookieOf]) (offered_run g (by simp [Seals.cookieOf]))) vl
      (show (3 : Party) ≠ 0 by decide) (show (2 : Party) ≠ 0 by decide) 0
  have first : macIn (reportsIn y)[0]! = Z.directed mu 1 1 3 f := macIn_report _ _ (.inl rfl) g
  have holds (x) : Z.Holds mu (third msg) 3 ⟨f, .inr (x, Z.directed mu 2 2 3 f)⟩ ↔ x = Z.directed mu 1 1 3 f := by
    subst hZ
    rw [directed_at M 0 named d mu f (o := 1) (e := 3) (by decide), directed_at M 0 named d mu f (o := 2) (e := 3) (by decide)]
    simp [Seals.Holds, third, Listing.others]
  have quiet₁ (x) : ¬ Code.Forges 0 Z N₁ (muAt a (image a.2 s) (third msg)) (third msg) 3 [⟨f, .inr (x, Z.directed mu 2 2 3 f)⟩] := by
    rintro ⟨-, z, hz, o, ho, -, no⟩
    obtain rfl := List.mem_singleton.1 hz
    rcases List.mem_pair.1 (show o ∈ [1, 2] from ho) with rfl | rfl
    exacts [no m₁, no m₂]
  have quiet₂ : ¬ Code.Forges 0 Z N₁ (muAt a (image a.2 s) (third msg)) (third msg) 2 [⟨f, .inl (Z.cookieOf mu 2 f)⟩] := by
    rintro ⟨-, z, hz, o, ho, -, no⟩
    obtain rfl := List.mem_singleton.1 hz
    obtain rfl := List.mem_singleton.1 ho
    exact no m₂
  have need₁ : Z.needed mu (third msg) 3 [⟨f, .inr (Z.directed mu 1 1 3 f, Z.directed mu 2 2 3 f)⟩] = .ok [g] := by
    rw [Seals.needed, if_pos ⟨fun z hz => List.mem_singleton.1 hz ▸ (holds _).2 rfl,
      by simp [Seals.rounding, third, Listing.nonces, Listing.least, f], by simp [third, Listing.nonces]⟩]
    simp [Seals.rounding, third, Listing.nonces, f]
  have need₂ : Z.needed mu (third msg) 2 [⟨f, .inl (Z.cookieOf mu 2 f)⟩] = .ok [g] := by
    simp [Seals.needed, Seals.Holds, Seals.rounding, third, Listing.nonces, Listing.least, f]
  have starts : Starts H (.of a (image a.2 s)) 0 b₁ (third msg).model := ⟨vl.distinct, fun e he x => by
    rcases Finset.mem_insert.1 he with rfl | he
    · exact (facts_hold (J := 0) (Z := Z) I₁.made vl x (.inl rfl) need₁ (quiet₁ _)).1
    · obtain rfl := Finset.mem_singleton.1 he
      exact (facts_hold (J := 0) (Z := Z) I₁.made vl x (.inr rfl) need₂ quiet₂).1⟩
  obtain ⟨w, N₂, b₂, r₂, f₂⟩ : ∃ w N₂ b₂, semB a s 0 key F κ (answer a (image a.2 s) 0 n Z (bring msg y (macIn (reportsIn y)[0]!))) N₁ b₁ =
      pure ((.ok w, N₂), b₂) ∧ N₂.forged = false := by
    have t₁ := takes_quiet (key := key) (F := F) (κ := κ) (b := b₁) (quiet₁ (Z.directed mu 1 1 3 f))
    have t₂ := takes_quiet (key := key) (F := F) (κ := κ) (b := b₁) quiet₂
    erw [need₁] at t₁
    erw [need₂] at t₂
    rw [first, move _ (l 1 3), semB]
    erw [sem_bind_ok _ _ _ t₁, sem_bind_ok _ _ _ t₂]
    rw [sem_bind, sem_need, sem_bookHost_ask, respond, if_pos starts]
    simp only [pure_bind, sem_bind, sem_modify, sem_pure]
    refine ⟨_, _, _, by rfl, ?_⟩
    exact f₁
  obtain ⟨st₂, H₂, J₂, -, -⟩ := step _ k₁ I₁ (joint_alive trivial _ (_, _) r₂) f₂
  refine ⟨y, st₁, H₁, ⟨w, st₂, H₂⟩, ⟨N₂, b₂, ?_, f₂⟩, fun x hx ne => ?_⟩
  · rw [relayed, serve_serve_pair, bringer]
    show _ <$> (Prog.ask _ _).serve (joint a s 0 n Z key F κ True) _ = _
    rw [ask_step _ _ _ J₁]
    exact (congrArg _ (ask_step _ _ _ J₂)).trans rfl
  · have t₁ := takes_quiet (key := key) (F := F) (κ := κ) (b := b₁) (quiet₁ x)
    rw [Seals.needed, if_neg fun z => ne (first ▸ (holds x).1 (z.1 _ (.head _)))] at t₁
    have r := (move x hx).trans (sem_bind_error _ _ _ t₁)
    obtain ⟨st', H', -⟩ := step _ k₁ I₁ (joint_alive trivial _ (_, _) r) f₁
    exact ⟨st', H'⟩

theorem sealed : Sealed := by
  intro mac
  let M : Names := ⟨fun j => List.replicate 32 (j.castLE (by norm_num)), List.replicate 64 0, 1#u32, mac, 0⟩
  have hM : M.Ok := ⟨fun i j e => by simpa [M, Fin.ext_iff] using congrArg (·[0]!) e, by simp [M], by simp [M]⟩
  obtain ⟨stored, hs⟩ := (stored_iff (K := (dealtAt (0, expand 0) 0 M (seals M 0 0 0) 0 (twice 0) 0).K) rfl hM.2.2 hM.2.1
    (fun _ => List.length_ofFn) (fun _ _ => List.length_ofFn) M.rules rfl rfl).2 Nunatak.Witness.seed_zero
  exact ⟨M, _, 0, 0, rfl, fair_zero hM 0 0 0 _ stored hs, rfl⟩

theorem insider (ev : Evaluates) : Insider := by
  rintro W C M ⟨⟨⟨a, t, key, seed, rules, U, Z, marks⟩, s, F, κ⟩, stored⟩ msg ⟨⟨hA, ht, s₁, s₂, sum⟩, ⟨hM, e₁, e₂, kd, hm⟩, ⟨e₃, e₄⟩, hk⟩ h
  dsimp only at hA ht s₁ s₂ sum e₁ e₂ kd hm e₃ e₄ hk ⊢
  subst ht e₁ e₂ e₃ e₄
  letI := C.X (oracles M F κ)
  obtain ⟨RD, ev⟩ := ev W
  have ST (e) := (ev (oracles M F κ) _ e _ (C.runs _) hm (hk e)).1
  let n : Named := ⟨key, F, κ⟩
  let mu := muOf H (.of a (image a.2 s)) msg
  have T : Truth s 2 n key F κ := ⟨fun _ _ => rfl, sum, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ => rfl⟩
  have I₀ : Code.Inv a s 2 M Z key F κ ⟨[], ∅, false⟩ ⟨[], 0, [], false⟩ ⟨∅, ∅, ∅⟩ :=
    ⟨.nil, rfl, by simp, fun _ _ _ h => absurd h List.not_mem_nil⟩
  have step := @both a s 2 n M Z key F κ _ hM kd T RD stored ST
  let g := (truthAt a s key F κ mu).g 0
  let f := Told.rounding 0 g
  obtain ⟨N₁, b₁, r₁, f₁, p₁, m₁⟩ : ∃ N' b', semB a s 2 key F κ (answer a (image a.2 s) 2 n Z (.nonces (slice (startBytes false msg []))))
      ⟨[], 0, [], false⟩ ⟨∅, ∅, ∅⟩ = pure ((.ok ([g], [Z.report mu 1 f]), N'), b') ∧ N'.forged = false ∧ N'.passed = [] ∧
      (1, mu, f) ∈ N'.made := by
    have v := once_valid false msg
    have e : [(once false msg).model.E₁, (once false msg).model.E₂].filter (· ≠ (2 : Party)) = [1] := by simp [once_roles]
    have i : (once false msg).model.items 0 = some (0, 1) := rfl
    simp only [answer, started_none h, v, semB, sem_bind, sem_need, sem_pure, pure_bind, not_true, if_false,
      sem_modify, e, once_listed, List.map_cons, List.map_nil, sem_mapM_cons, sem_mapM_nil, reports]
    rw [sem_bookHost_ask, respond, if_pos v.distinct]
    simp only [pure_bind, i, Option.map_some, Option.getD_some]
    refine ⟨_, _, by rfl, ?_⟩
    exact ⟨rfl, rfl, List.mem_cons_self⟩
  obtain ⟨st₁, H₁, -, k₁, I₁⟩ := step _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩ I₀ (joint_alive trivial _ (_, _) r₁) f₁
  let c := f.bytes ++ 0 :: Z.cookieOf mu 1 f
  have v := once_valid true msg
  have starts : Starts H (.of a (image a.2 s)) 2 b₁ (once true msg).model := ⟨v.distinct, fun e he x => by
    rcases Finset.mem_insert.1 he with rfl | he
    · exact (facts_hold (J := 2) (Z := Z) I₁.made v x (.inl rfl) (once_needed Z mu msg 1 g) (by
        rintro ⟨-, y, hy, o, ho, -, no⟩
        obtain rfl := List.mem_singleton.1 hy
        obtain rfl := List.mem_singleton.1 ho
        exact no m₁)).1
    · exact absurd (Finset.mem_singleton.1 he) x⟩
  have lists : (once true msg).model.Lists (0, 0) := (lists_iff v).2 (List.mem_singleton.2 rfl)
  obtain ⟨w1, b₂, r₂⟩ : ∃ w1 b₂, semB a s 2 key F κ (answer a (image a.2 s) 2 n Z
      (.attempts (slice (startBytes true msg [c])) (slice (startBytes true msg [c])) 0)) N₁ b₁ =
      pure ((.ok [((truthAt a s key F κ mu).w1 (0, 0), heldAt a 2 F κ mu 1 (0, 0))],
        { N₁ with passed := [⟨once true msg, 0, w1⟩] }), b₂) := by
    rw [relay_attempts h (by simp [Seals.cookieOf]) (by simp [Seals.cookieOf]) 0, if_pos (by decide), if_neg (by decide),
      semB]
    erw [sem_bind_ok _ _ _ (takes_own (e := 1) m₁)]
    rw [pure_bind, sem_bind, sem_need, sem_bookHost_ask, respond, if_pos starts]
    simp only [pure_bind, sem_bind, sem_modify, sem_pure, p₁, List.nil_append, if_pos lists]
    exact ⟨_, _, by rfl⟩
  obtain ⟨st₂, H₂, -, k₂, I₂⟩ := step _ k₁ I₁ (joint_alive trivial _ (_, _) r₂) f₁
  let p : Passed := ⟨once true msg, 0, w1⟩
  obtain ⟨hk₂, G₂⟩ : ({ N₁ with passed := [p] } : Notes).passed[0]? = some p ∧ Good a s key F κ p { N₁ with passed := [p] } b₂ := by
    rcases I₂.entry 0 with ⟨-, x⟩ | ⟨_, q, -, x, y⟩
    · cases x
    · cases x; exact ⟨rfl, y.2.1⟩
  let X : Ctx := ⟨a, s, 2, n, key, F, κ, p⟩
  let ch := cOf H mu ((truthAt a s key F κ mu).w1 (0, 0))
  let val := partOf a.2 key F mu ch 1 (0, 0)
  let tag := (lows.map fun r => heldAt a 2 F κ mu 1 (0, 0) r + ∑ k, (ch k : Fq) • keyTags (κ 2 1) (key 1) r k).sum
  have shown : shownBy X.L₂ (0, 0) lows = claimOn lows val tag := by
    show claimOn lows val (lows.map fun r => (heldAt a 2 F κ mu 1 (0, 0) r + 0) + _).sum = _
    simp only [add_zero]; rfl
  have ok : X.L₁.Holds ⟨(0, 0), claimOn lows val tag, .none⟩ :=
    shown ▸ holds_shown (C := X) (fun _ => rfl) (other_E₂ v) other_E₁ (0, 0) lows_nodup .none
  have seven (x) : X.L₁.step7 (heard a s 2 key F κ p (bytes (slice (claimBytes lows val x)).val)) =
      if x = tag then .ok (X.L₁.answer7 [⟨(0, 0), claimOn lows val x, .none⟩] []) else .error .Tag := by
    have r := read6_bytes (fun _ => val) (fun _ => x) [(0, 0)]
    rw [List.flatMap_singleton] at r
    rw [heard, if_pos (by rfl), slice_val (by rw [claimBytes_length]; simp [lows]), Setting.step7,
      show X.L₁.items = [(0, 0)] from rfl, r, Setting.refusal]
    by_cases e : x = tag
    · subst e; simp only [List.map_cons, List.map_nil, List.findSome?_cons, if_pos ok, if_true]; rfl
    · have no : ¬ X.L₁.Holds ⟨(0, 0), claimOn lows val x, .none⟩ := fun z => by
        unfold Setting.Holds claimOn at z ok
        dsimp only at z ok
        exact e (z.trans ok.symm)
      simp only [List.map_cons, List.map_nil, List.findSome?_cons, if_neg no, if_neg e]; rfl
  refine ⟨some (.ok ([g], [Z.report mu 1 f])), st₁, (truthAt a s key F κ mu).w1 (0, 0), heldAt a 2 F κ mu 1 (0, 0), st₂, H₁, ?_, ?_,
    fun x ne => ?_⟩
  · show host 2 _ (attemptOn msg (cookieIn (Z.report mu 1 f)) (cookieIn (Z.report mu 1 f))) _ = _
    rw [cookieIn_report]; exact H₂
  · obtain ⟨b₃, r₃, -⟩ := answer_step7 (Z := Z) T hk₂ G₂ (show (1 : Party) ≠ 2 by decide) (slice (claimBytes lows val tag))
    rw [show (settingAt a s 2 key F κ p p.s.model.E₁).step7 _ = _ from seven tag, if_pos rfl] at r₃
    obtain ⟨st₃, H₃, -⟩ := step _ k₂ I₂ (joint_alive trivial _ (_, _) r₃) f₁
    exact ⟨_, st₃, H₃⟩
  · obtain ⟨b₃, r₃, -⟩ := answer_step7 (Z := Z) T hk₂ G₂ (show (1 : Party) ≠ 2 by decide) (slice (claimBytes lows val x))
    rw [show (settingAt a s 2 key F κ p p.s.model.E₁).step7 _ = _ from seven x, if_neg (show x ≠ tag from ne)] at r₃
    obtain ⟨st₃, H₃, -⟩ := step _ k₂ I₂ (joint_alive trivial _ (_, _) r₃) f₁
    exact ⟨st₃, H₃⟩

end Refine.Stateless.Witness
