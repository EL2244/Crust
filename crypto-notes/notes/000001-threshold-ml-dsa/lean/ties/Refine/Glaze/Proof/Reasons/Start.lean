import Refine.Glaze.Proof.Reasons.Run
/-! # Reasons at Pool1 -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {i : Party Y.ρ} {S : Finset (Party Y.ρ)}

theorem opening_some {m id B} (e : opening₁ S m = some (id, B)) :
    B < 2 ^ 16 ∧ m = str id ++ two S.card ++ (across (G := Y.G) S (two ·)).flatten ++ two B :=
  anyOf_some (P := fun x : B32 × ℕ => x.2 < 2 ^ 16 ∧ m = str x.1 ++ two S.card ++ (across (G := Y.G) S (two ·)).flatten ++ two x.2) e
theorem admit_bare (X : Outer) (hρ : Y.ρ ∈ rows) (d f) {σ : Signer} (h : σ.coins = none) (m : Bytes) :
    admit (programsFor X d i S f) (Y.numbers X d.1) (keyFor X d i S) σ m =
      .error (if ∃ S' : Finset (Party Y.ρ), S'.card = Y.ρ.T ∧ opening₁ S' m ≠ none then .coordinator else .malformed) := by
  have KK := row_facts hρ
  have kb {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
  have fits : (keyFor X d i S).Fits (programsFor X d i S f) (Y.numbers X d.1) := by
    refine ⟨?_, rfl, rfl, rfl, rfl, List.length_ofFn, List.length_ofFn, rfl, Int.natCast_pos.2 KK.2.2.1, Int.ofNat_lt.2 KK.2.2.2,
      rfl, rfl, rfl, rfl⟩
    rw [prog_digest _ _ _ _ _ (by decide)]; rfl
  have sound : (keyFor X d i S).Sound (Y.numbers X d.1) := ⟨rfl, rfl⟩
  unfold admit
  generalize e : Parse.all _ m = v
  rcases v with a | ⟨id, set, B⟩
  · rw [all_err e, if_neg]
    · rfl
    rintro ⟨S', c, o⟩
    obtain ⟨⟨id, B⟩, o⟩ := Option.ne_none_iff_exists'.1 o
    obtain ⟨hB, rfl⟩ := opening_some o
    have card : S'.card < 2 ^ 16 := ((Finset.card_le_univ S').trans (Fintype.card_fin _).le).trans_lt KK.2.1
    refine absurd (e.symm.trans (Parse.all_ok.2 (?_ : _ = some ((str id, (across (G := Y.G) S' (two ·)).map number, B), [])))) nofun
    simp only [Parse.bind_some, Parse.guard_some, Parse.pure_some, Prod.mk.injEq, List.append_assoc]
    refine ⟨_, _, Honest.take_app (str_length id), _, _, Honest.two_app card, (), _, ⟨c, rfl⟩, _, _,
      Honest.many_app (across_length _) fun b hb => ?_, B, [], ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨j, -, rfl⟩ := mem_across.1 hb; exact Honest.two_length _
    · simpa only [List.append_nil] using Honest.two_app (s := []) hB
  simp only [kb, need, fits, sound, h, if_true]
  rw [Parse.all_ok] at e
  simp only [Parse.bind_some, Parse.guard_some, Parse.pure_some, Prod.mk.injEq] at e
  obtain ⟨_, _, h1, _, _, h2, _, _, ⟨rfl, rfl⟩, x, _, h3, _, _, h4, ⟨rfl, rfl, rfl⟩, rfl⟩ := e
  have l := Parse.many_shape h3
  have twos : x = (x.map number).map two := by
    rw [List.map_map]
    exact (List.map_id x).symm.trans (List.map_congr_left fun b hb => by
      have := le_number b; rw [l.2.1 b hb] at this; exact this.symm)
  have em := Parse.take_eq h1
  rw [Parse.num_eq h2, Parse.many_eq h3, Parse.num_eq h4, List.append_nil] at em
  obtain ⟨id, rfl⟩ := exists_str (Parse.take_le h1).1
  by_cases ok : (x.map number).Pairwise (· < ·) ∧ ∀ j ∈ x.map number, j < (Y.numbers X d.1).n
  · obtain ⟨S', eS⟩ := exists_set (G := Y.G) ok.1 ok.2
    have c : S'.card = Y.ρ.T := by rw [← across_length (G := Y.G) (S := S') (·.val), eS, List.length_map, l.1]; rfl
    have yes : ∃ S' : Finset (Party Y.ρ), S'.card = Y.ρ.T ∧ opening₁ S' m ≠ none := ⟨S', c, fun n => anyOf_none n (id, _) ⟨Parse.num_lt h4, by
      rw [em, twos, ← eS, across_map, c, List.append_assoc, List.append_assoc]; rfl⟩⟩
    rw [if_pos ok, if_pos yes]
    simp only [kb]
    split_ifs <;> rfl
  · suffices no : ¬ ∃ S' : Finset (Party Y.ρ), S'.card = Y.ρ.T ∧ opening₁ S' m ≠ none by rw [if_neg ok, if_neg no]; rfl
    rintro ⟨S', c, o⟩
    obtain ⟨⟨id', B'⟩, o⟩ := Option.ne_none_iff_exists'.1 o
    obtain ⟨-, e⟩ := opening_some o
    have p := Honest.many_app (s := two B') (w := 2) (across_length (G := Y.G) (S := S') (two ·)) fun b hb => by
      obtain ⟨j, -, rfl⟩ := mem_across.1 hb; exact Honest.two_length _
    have a1 := Honest.take_app (s := two S'.card ++ ((across (G := Y.G) S' (two ·)).flatten ++ two B')) (str_length id')
    rw [← List.append_assoc, ← List.append_assoc, ← e, h1] at a1
    have a1 := (Prod.ext_iff.1 (Option.some.inj a1)).2
    dsimp only at a1
    subst a1
    have card : S'.card < 2 ^ 16 := ((Finset.card_le_univ S').trans (Fintype.card_fin _).le).trans_lt KK.2.1
    rw [Honest.two_app card] at h2
    have h2 := (Prod.ext_iff.1 (Option.some.inj h2)).2
    dsimp only at h2
    subst h2
    rw [c] at p
    cases h3.symm.trans p
    have nums : (across (G := Y.G) S' (two ·)).map number = across (G := Y.G) S' (·.val) := by
      rw [across_map]
      exact across_congr fun j _ => by rw [two, number_le, Nat.mod_eq_of_lt ((j.isLt.trans KK.2.1).trans_eq (by norm_num))]
    rw [nums] at ok
    exact ok ⟨List.pairwise_map.2 ((List.pairwise_lt_finRange _).filter _), fun j hj => by obtain ⟨j, -, rfl⟩ := mem_across.1 hj; exact j.isLt⟩

/-- What listen does after the reply to a request for Pool1. -/
def begun (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (m : Bytes) (t : Watch Y) (y : Option Bytes) : Option (Except Abort Bytes) × Watch Y :=
  match opening₁ S m with
  | some (id, B) => if ∑ p ∈ insert (id, B) t.asked.toFinset, p.2 * Y.ρ.K ≤ Y.n.Qa ∧ t.asked.length < Y.Qr then
      let t := { t with asked := (id, B) :: t.asked }
      if B ≠ 0 ∧ t.Serves i id S B then match y with
        | some out => let set := across (G := Y.G) S (·.val)
          (some (.ok out), (t.took i id).put i S (some ⟨str id, set, set.idxOf i.val, B, [], [], [], [], [], [[out.take 64]], [],
            (out.drop 64).take 64, [], out.drop 128, [], [], [], .started, none, .replicate B .fresh⟩))
        | none => (some (.error .nobody), t.took i id)
      else (some (.error .coordinator), t)
    else (none, t)
  | none => (some (.error (if ∃ S' : Finset (Party Y.ρ), S'.card = Y.ρ.T ∧ opening₁ S' m ≠ none then .coordinator else .malformed)), t)
theorem listen_begun (φ k) (hi : HasSigner i S) (m : Bytes) (t : Watch Y) :
    listen φ k (.inr (.send i S (.start m))) t = call (R := Replies Y) (.inr (.send i S (.start m))) >>= fun y => pure (begun i S m t y) := by
  unfold listen
  dsimp only
  rw [if_neg (not_not.2 hi)]
  refine congrArg _ (funext fun y => congrArg pure ?_)
  unfold begun
  rcases opening₁ S m with _ | ⟨id, B⟩
  · rfl
  · cases y <;> rfl

attribute [local irreducible] Sealed.commit grown Sealed.keyed in
theorem heeded_start (hg : Y.Drawn g) (hk : Keys dealt) (hi : HasSigner i S) (m : Bytes) (h : Coupled K g pub dealt (.inr (.send i S (.start m)))) :
    Heeded K g pub dealt (.inr (.send i S (.start m))) := by
  refine heeded_of h (·.bind Except.toOption) (host_told i S _) (fun t y => pure (begun i S m t y)) (listen_begun _ _ hi m)
    fun s w ⟨t, c, sim⟩ ws a ha ⟨_, _, sim'⟩ => ?_
  have none' := (sim.signers i S hi).1
  have same : ({ s.signers i S with coins := none } : Signer) = s.signers i S := by rw [← none']
  have bare {seed B s'} (ha : a ∈ (runsTold K g dealt i S (.start m) seed B (s.signers i S) s').support) : a = (some (.error
      (if ∃ S' : Finset (Party Y.ρ), S'.card = Y.ρ.T ∧ opening₁ S' m ≠ none then .coordinator else .malformed)),
      after₅ s' i S (.start m) (.error .nobody) (s.signers i S)) := by
    obtain ⟨f, y, σ', e, rfl⟩ := told_support ha sim'.sound
    rw [Request.call, Signer.step, Signer.start, admit_bare _ hk.row _ _ none'] at e
    cases e; rfl
  suffices ∃ w', begun i S m w (a.1.bind Except.toOption) = (a.1, w') ∧ Watches w' a.2 from this
  rw [hostTold, if_neg (not_not.2 hi)] at ha
  obtain ⟨seed, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  unfold begun
  dsimp only at ha
  rcases eo : opening₁ S m with _ | ⟨id, B⟩ <;> rw [eo] at ha <;> dsimp only at ha ⊢
  · rw [bare ha]
    exact ⟨w, rfl, Watches.still ws.pools hi rfl rfl, ws.coins, ws.caps⟩
  rw [ws.caps.1]
  split at ha <;> rename_i caps
  swap
  · rw [(PMF.mem_support_pure_iff _ _).1 ha, if_neg caps]; exact ⟨w, rfl, ws⟩
  rw [if_pos caps]
  obtain ⟨r, hr, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  have idle (e : r = (none, s.ideal)) (n : ¬ (B ≠ 0 ∧ Watch.Serves { w with asked := (id, B) :: s.asked } i id S B)) :
      ∃ w', (some (Except.error Abort.coordinator), { w with asked := (id, B) :: s.asked }) = (a.1, w') ∧ Watches w' a.2 := by
    subst e
    rw [show (Option.map _ none : Option Coins) = none from rfl, same] at ha
    rw [bare ha, if_pos ⟨S, hi.2.2.1, by rw [eo]; nofun⟩]
    exact ⟨_, rfl, Watches.still ws.pools hi rfl rfl, ws.coins, rfl, ws.caps.2⟩
  by_cases z : B = 0
  · rw [if_pos z] at hr
    have n : ¬ (B ≠ 0 ∧ Watch.Serves { w with asked := (id, B) :: s.asked } i id S B) := fun c => c.1 z
    rw [if_neg n]; exact idle ((PMF.mem_support_pure_iff _ _).1 hr) n
  rw [if_neg z] at hr
  rcases take_law ws hr with ⟨n, e⟩ | ⟨sv, ⟨v, ev⟩, untaken, coins⟩
  · have n : ¬ (B ≠ 0 ∧ Watch.Serves { w with asked := (id, B) :: s.asked } i id S B) := fun c => n c.2
    rw [if_neg n]; exact idle e n
  rw [if_pos ⟨z, sv⟩]
  obtain ⟨hB, rfl⟩ := opening_some eo
  obtain ⟨q, hq, -, qB, -⟩ := (serves_iff ws ..).1 sv
  have small : B * Y.ρ.K < 2 ^ 16 := qB ▸ sim.sizes id q hq
  obtain ⟨f₀, y, σ', e, rfl⟩ := told_support ha sim'.sound
  obtain ⟨k1, k2, k3, k4⟩ := sim.keys i
  generalize hu : supplied g i seed (.inr (.pool1 id S B)) = u
  choose f hf using fun b => fixed_still (argued g) _ (still_commit (blockAt g i u (c.state i) id S b) (id, i, b))
  obtain ⟨-, make⟩ := make_text i u (c.state i) id S B (K.reads g B hg) hk.row (dealt i) k3 (hk.passes i S hi).1 seed hu.symm small (v · i) hf f₀
  generalize hP : poolAt (g := g) i u (c.state i) id S B (v · i) f (programsFor (K.X g B) (dealt i) i S f₀).H = P at make
  have pc : (delivered g dealt (K.X g B) i S id B (v · i)).shares = P.coins := by
    rw [← hP]
    exact List.map_congr_left fun n hn => by
      rw [← k4]; exact congrArg coin (if_pos (List.mem_range.1 hn)).symm
  have adm := admit_text i id S B (K.X g B) hk.row (dealt i) f₀ hi hB (Nat.pos_of_ne_zero z)
    (σ := { s.signers i S with coins := some (delivered g dealt (K.X g B) i S id B (v · i)) }) (c := P.coins)
    (by rw [← hP]; exact (List.length_map _).trans List.length_range)
    (fun a => untaken (sim.took i hi.1 id (.inr (.inr (.inr ⟨S, a⟩))))) (by rw [← pc]; simp only [delivered])
  have pid : P.id = str id ∧ P.set = across (G := Y.G) S (·.val) ∧ P.place = (across (G := Y.G) S (·.val)).idxOf i.val ∧ P.blocks = B ∧
    P.roots = [] ∧ P.tossCommits = [] ∧ P.checkCommits = [] ∧ P.link = .started ∧ P.toss = none ∧ P.state = .replicate B .fresh :=
    hP ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [pid.1, pid.2.1, pid.2.2.1] at make
  rw [ev, Option.map_some, Request.call, Signer.step, Signer.start, adm] at e
  dsimp only at e
  rw [Run.keep, ExceptT.run_bind] at e
  erw [make] at e
  split at e <;> cases e
  swap
  · exact ⟨_, rfl, Watches.still ws.pools hi rfl rfl, coins, rfl, ws.caps.2⟩
  obtain ⟨_, _, r', _, -, -, -, L⟩ := sim'.live (p := P) hi (by simp [after₅])
  obtain ⟨o1, o2, o3, -⟩ := L.own
  refine ⟨_, rfl, Watches.put (w := Watch.took { w with asked := (id, B) :: s.asked } i id) ws.pools rfl (.some ?_), coins, rfl, ws.caps.2⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := pid
  refine ⟨⟨p1.symm, p2.symm, p3.symm, p4.symm⟩, ⟨?_, ?_, ?_⟩, ⟨p5.symm, p6.symm, p7.symm⟩, by rw [p8]; trivial, by rw [p9]; exact .none,
    by rw [p10], fun n => ?_⟩
  · show List.take 64 _ = _
    rw [List.append_assoc, List.take_left' (by rw [← o1, str_length])]
  · show List.take 64 (List.drop 64 _) = _
    rw [List.append_assoc, List.drop_left' (by rw [← o1, str_length]), List.take_left' (by rw [← o2, str_length])]
  · exact List.drop_left' (by rw [List.length_append, ← o1, ← o2, str_length, str_length])
  · rw [p10]
    show SameBlock (List.replicate B Block.fresh)[n]! _
    by_cases l : n < B
    · rw [getElem!_pos _ _ (by simpa)]; simp [SameBlock]
    · rw [getElem!_neg _ _ (by simpa using l)]; trivial

end Refine.Glaze.Play
