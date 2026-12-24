import Coordinator.JPlay
import Coordinator.DHolds2
import Coordinator.JStand
import Coordinator.JValid
import Coordinator.JTop
/-! From the claims on the specification to the statement on phases. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {R : Coordinator} {ask : Lang.Proc} {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {o : Ops}
  {c : Docket} {w : World Store} {G : Nat → Option SP} {s : Sheet} {k : Key}
open Skel (Prog)
open Orc

abbrev Seen := Stage PartySlots × Mat × List Docket.Spot × Option Bool
noncomputable def lookF (c : Docket) (w : World Store) (s : Stage PartySlots) : Orc Seen :=
  let pk := c.seen.nat.take 2592
  (Fips.matA (pk.take 32)).bind fun A => (hash .shake256 pk 64).bind fun tr => .ask (.shake256, tr ++ c.M.nat, 0) fun μ =>
    ((List.range (min (nonces c.I).length 3)).mapM (c.spot w s.good A μ)).bind fun zs =>
      (Fips.verify pk c.M.nat (s.told.drop 516)).map (s, A, zs, ·)
/-- The claims that rest on the premises fail. -/
def Astray (W : Num → Com) (c : Docket) (w : World Store) (s : Stage PartySlots) (A : Mat) (zs : List Docket.Spot) : Prop :=
  let done := s.told.getD 1 0 ≠ 0; let over := s.told.getD 2 0 ≠ 0; let later := back c.I (s.told.headD 0)
  let all := s.good.length = c.S.length; let waves := if all then 4 else if ∀ k, k < c.S.length → Honest W (c.who k) then 5 else 8
  (∃ k, k < 128 ∧ Honest W (c.who k) ∧ (s.Names k ∨ ∃ u, ¬ c.Spare w s k u 1)) ∨ s.told.getD 3 0 ≠ 0 ∨ (∃ k ∈ s.good, s.Late k) ∨
    (9 ≤ s.lates ∧ ¬ over) ∨ (∀ k ∈ s.good, s.queue k = []) ∧
      ((∃ k ∈ s.good, (s.Keyed k ∧ ∃ u ∈ later, ¬ c.Spare w s k u 0) ∨ over ∧ ¬ c.Closed s k) ∨
        ((W c.d).f < s.good.length ∧ done ∧ ¬ c.Stands w s.good A zs s.told) ∨
        c.Wide W s.good ∧ (over ∨ waves ≤ s.full) ∧ ¬ (done ∧ (later = [] ∨ ∀ k ∈ s.good, s.Keyed k) ∧ (all → over)))
noncomputable def badF (W : Num → Com) (c : Docket) (w : World Store) (x : Seen) : Bool :=
  decide (x.1.flag = true ∨ (x.1.told.drop 516 ≠ [] ∧ x.2.2.2 ≠ some true) ∨ ¬ w.NoGood W ∧ c.Agreed W w ∧ Astray W c w x.1 x.2.1 x.2.2.1)
attribute [local irreducible] Fips.verify Fips.matA Threshold.hash Docket.spot Key.pk Docket.stage ghost
theorem amiss_eq (s : Stage PartySlots) : amiss W c w s = (lookF c w s).map (badF W c w) := by
  unfold amiss lookF
  simp only [bind_eq, pure_eq, Prog.map, bind_bind, ask_bind, ret_bind]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (decide_eq_decide.2 Iff.rfl))))))
theorem failed_eq {m} (B : Player PartySlots) : failed m R W c w B = ((c.stage m R W w B).bind fun r => lookF c w r.2).map (badF W c w) := by
  simp only [failed, amiss_eq, bind_map']
theorem look_budget (s : Stage PartySlots) : (lookF c w s).Budget (fun _ => 1) 4096 := by
  have a : ∀ x, (Fips.matA x).Budget (fun _ => 1) 896 := fun x => by unfold Fips.matA; exact budget_map (expandA_budget _) _
  unfold lookF
  refine ((a _).bind (m := 1 + 1700) fun _ => (budget_one _ (Nat.le_refl _)).bind fun _ => ?_).mono (by decide)
  exact ⟨by dsimp only; decide, fun _ => ((budget_mapM (spot_budget _ _) _).bind fun _ => budget_map (verify_budget ..) _).mono
    (by rw [List.length_range]; have := Nat.min_le_right (nonces c.I).length 3; dsimp only; omega)⟩
theorem look_fst (s : Stage PartySlots) : Always O (fun x => x.1 = s) (lookF c w s) := by
  unfold lookF
  refine Always.bind (Always.triv.mono fun _ _ => Always.bind (Always.triv.mono fun _ _ => ?_))
  exact Always.bind (Always.triv.mono fun _ _ => Always.map (Always.triv.mono fun _ _ => rfl))
theorem look_gives (hO : Tied O o) (e : c.seen.nat.take 2592 = k.pk) (hM : c.M.nat ≠ []) (s : Stage PartySlots) {v} (g : Gives O (Fips.verify k.pk c.M.nat (s.told.drop 516)) v) :
    Gives O (lookF c w s) (s, o.E.xa k.ρ, (List.range (min (nonces c.I).length 3)).map (spotOf o c w s.good k), v) := by
  unfold lookF
  dsimp only
  rw [e, (pk_facts k).2.1]
  refine Gives.bind (hO.xa _ ▸ Prog.gives_matA O _) ((gives_64 O _).bind ?_)
  have m : O (.shake256, bytesOf (O (.shake256, k.pk, 0)) ++ c.M.nat, 0) = (sheetOf c k).mu o := by
    rw [hO.H _ (by have := List.length_pos_iff.2 hM; rw [List.length_append, length_bytesOf]; omega), hO.H _ (by rw [(pk_facts k).1]; decide)]; rfl
  show Gives O (Prog.bind (List.mapM (c.spot w s.good _ (O _)) _) _) _
  rw [m]
  exact (gives_mapM _ fun j _ => spot_gives hO j).bind (g.map _)

theorem getD_short {l : Bytes} (h : l = [] ∨ l = [0, 0, 1]) {n : Nat} (hn : n ≠ 2) : l.getD n 0 = 0 := by
  rcases h with rfl | rfl
  · rfl
  · match n, hn with
    | 0, _ | 1, _ | _ + 3, _ => rfl
theorem silent_safe {U : Setup} (hW : ∀ d, (W d).Fit) (hL : Laid code Rep) (h : Cast c (Rep W U o) o U w G) {st : Stage PartySlots}
    (k : Silent (Rep W U o) (Rep' o) o U W c w G st) (ag : c.Agreed W w) (A zs) : ¬ Astray W c w st A zs := by
  obtain ⟨-, t, -, k⟩ := k
  obtain ⟨k1, k2⟩ := k ag
  replace k1 := fun n m => List.ne_nil_of_mem (k1 n m)
  have z : ∀ n, n ≠ 2 → st.told.getD n 0 = 0 := fun n => getD_short (t.imp_left (·.1))
  rintro (⟨n, -, -, a | ⟨x, a⟩⟩ | a | ⟨n, -, a⟩ | ⟨a, b⟩ | ⟨q, ⟨n, m, -⟩ | ⟨-, a, -⟩ | ⟨a, -⟩⟩)
  · exact a (z _ (by omega))
  · exact a (spare_of hL h fun Q g => ⟨Q, k2 n Q g, (h.up n Q g).1, fun _ m _ => m, fun e => absurd rfl e⟩)
  · exact a (z _ (by omega))
  · exact a (z _ (by omega))
  · rcases t with t | t
    · omega
    · exact b (by rw [t]; decide)
  · exact k1 n m (q n m)
  · exact a (z _ (by omega))
  · obtain ⟨n, m⟩ := List.exists_mem_of_length_pos (l := st.good) (by have := a.1; unfold Com.least at this; omega)
    exact k1 n m (q n m)
theorem led_safe (H : Holds) (H' : Holds2) (hL : Laid code Rep) (h : Cast c (Rep W (setup W hW) o) o (setup W hW) w G) {st : Stage PartySlots} {l : List Move}
    (hs : c.Has (sheetOf c k)) (nd : st.good.Nodup) (gd : ∀ n ∈ st.good, n < (sheetOf c k).S.length ∧ Honest W (c.who n)) {y : Pit}
    (ey : y = l.foldl (Pit.move o (setup W hW) (sheetOf c k) (c.hon W) (st.good.map (sheetOf c k).at)) (.start (sheetOf c k) (atPlace (sheetOf c k) G)))
    (lk : Link (Rep W (setup W hW) o) (Rep' o) o (setup W hW) (sheetOf c k) st y) (ag : c.Agreed W w)
    (ca : Calm o (setup W hW) (sheetOf c k) (c.hon W) (atPlace (sheetOf c k) G) y.D) {x : Bat}
    (ba : Base o (setup W hW) (sheetOf c k) (c.hon W) (atPlace (sheetOf c k) G) x) (ti : Plenty W c G → Tie o.E k x.x x.ka) :
    ¬ Astray W c w st (o.E.xa k.ρ) ((List.range (min (nonces c.I).length 3)).map (spotOf o c w st.good k)) := by
  have F := H o _ _ _ (st.good.map (sheetOf c k).at) _ x l ba
  have F' := H' o _ _ _ (st.good.map (sheetOf c k).at) _ x l ba
  have p24 : phNo c.I < 24 := hs.req.2.2.2.1
  have sd := @stands_of code Rep W hW o c w G k st.good hL hs h x ba nd
  obtain ⟨f0, -, f2, -, -, -, -, f3, f4, f5, f6⟩ := has_facts hs
  obtain ⟨t1, t2, t3, -⟩ := has_head hW hs ag.1
  have eI : (sheetOf c k).I = c.I := rfl
  generalize sheetOf c k = s at *
  dsimp only at F F'
  rw [← ey, ← lk.same.1, ← lk.same.2.2.1, eI] at F
  rw [← ey, ← lk.same.1, eI] at F'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := F ca
  have hon : ∀ n, n < s.S.length → (c.hon W (s.at n) ↔ Honest W (c.who n)) := fun n hn => by
    unfold Docket.hon; rw [← (f3 n hn).1]; rfl
  have pl : ∀ n, n < s.S.length → atPlace s G (s.at n) = G n := fun n hn => by rw [atPlace, (f3 n hn).2.2]
  have lt : ∀ n, Honest W (c.who n) → n < s.S.length := fun n a => Classical.byContradiction fun z => by
    have := a.1; have := (hW (c.who n).1).2.2.2.1; have := (f4 n (by omega)).2; omega
  have keep : ∀ n Q, Honest W (c.who n) → G n = some Q → ∃ Q', y.P (s.at n) = some Q' ∧
      Sat (Rep W (setup W hW) o) o (setup W hW) (some Q') (st.side n) ∧ Q'.dead = false ∧ ∀ v ∈ Q.unused, v ∉ c.I → v ∈ Q'.unused := fun n Q a g => by
    have hn := lt n a
    have sa := h.sat n
    rw [g] at sa
    obtain ⟨-, z, -, r, h4⟩ := sa
    have d := (h.up n Q g).1
    obtain ⟨_, cs, _, la⟩ := hL.lay _ _ _ _ _ r (h4 d) d
    obtain ⟨Q', e, up, un⟩ := h5 _ (f3 n hn).2.1 Q ((hon n hn).2 a) ((pl n hn).trans g) ⟨d, la.up.1, cs, la.up.2.1, la.up.2.2.1⟩
    exact ⟨Q', e, e ▸ lk.side n hn, up.1, un⟩
  have nx : (st.good.map s.at).Nodup := List.pairwise_map.2 (nd.imp_of_mem fun {a b} p q ne e => ne (by
    rw [← (f3 a (gd a p).1).2.2, e, (f3 b (gd b q).1).2.2]))
  have sub : ∀ i ∈ st.good.map s.at, i ∈ s.S ∧ c.hon W i := fun i m => by
    obtain ⟨n, p, rfl⟩ := List.mem_map.1 m
    exact ⟨(f3 n (gd n p).1).2.1, (hon n (gd n p).1).2 (gd n p).2⟩
  obtain ⟨h6, h7⟩ := h6 nx lk.same.2.2.2.1 sub
  rintro (⟨n, hn, ho, a | ⟨v, a⟩⟩ | a | ⟨n, m, a⟩ | ⟨a, b⟩ | ⟨q, r⟩)
  · exact (h1 n hn a).2 ((hon n (lt n ho)).2 ho)
  · exact a (spare_of hL h fun Q g => let ⟨Q', _, b1, b2, b3⟩ := keep n Q ho g; ⟨Q', b1, b2, b3, fun e => absurd rfl e⟩)
  · exact a h2
  · exact a (h6 n (gd n m).1 (List.mem_map_of_mem m))
  · exact b (h4 a)
  have q' : ∀ i ∈ st.good.map s.at, y.queue i = [] := fun i m => by
    obtain ⟨n, p, rfl⟩ := List.mem_map.1 m
    rw [← lk.queue.1]; exact q n p
  obtain ⟨g1, g2, g3⟩ := h7 q'
  obtain ⟨g4, g5⟩ := F' ca nx lk.same.2.2.2.1 fun i m => ⟨(sub i m).1, (sub i m).2, q' i m⟩
  rcases r with ⟨n, m, ⟨a, v, b, z⟩ | ⟨a, z⟩⟩ | ⟨a, b, z⟩ | ⟨a, b, z⟩
  · exact z (spare_of hL h fun Q g => let ⟨Q', b0, b1, b2, b3⟩ := keep n Q (gd n m).2 g
      ⟨Q', b1, b2, b3, fun _ => ⟨rfl, g2 n Q Q' (gd n m).1 (List.mem_map_of_mem m) a ((pl n (gd n m).1).trans g) b0 v b⟩⟩)
  · obtain ⟨Q, e, -⟩ := g1 _ (List.mem_map_of_mem m)
    obtain ⟨Q', b0, ⟨-, v, b1, r, h4⟩, d, -⟩ := keep n Q (gd n m).2 ((pl n (gd n m).1).symm.trans e)
    obtain ⟨_, _, _, la⟩ := hL.lay _ _ _ _ _ r (h4 d) d
    exact z ⟨v, b1, la.shut _ p24 fun φ u e => g4 a _ (List.mem_map_of_mem m) Q' b0 φ u (eI ▸ e)⟩
  · have al : ∀ n ∈ st.good, Honest W (c.who n) ∧ ∃ Q, G n = some Q ∧ ∀ u ∈ c.I, u ∈ Q.unused := fun n m =>
      let ⟨Q, e, _, un⟩ := g1 _ (List.mem_map_of_mem m); ⟨(gd n m).2, Q, (pl n (gd n m).1).symm.trans e, un⟩
    exact z (sd (t2 ▸ a) al (ti ⟨_, nd, a, fun n m => (al n m).2.imp fun _ e => e.1⟩) (h3 b))
  · have ln : c.S.length = s.S.length := by rw [f0, List.length_map]
    obtain ⟨a1, a2, a3⟩ := a
    have wd : WideS s (st.good.map s.at) := ⟨by rw [List.length_map, t3]; omega, by
      rw [t1, List.filter_map, List.length_map]
      exact Nat.le_trans a3 (Nat.le_of_eq (congrArg List.length (List.filter_congr fun n m =>
        decide_eq_decide.2 (by rw [(f3 n (gd n m).1).1]; exact f6 _))))⟩
    have al : st.good.length = c.S.length → s.S ⊆ st.good.map s.at := fun e =>
      subset_of_nodup_of_length_le nx f2 (fun j p => (sub j p).1) (by rw [List.length_map]; omega)
    have fu := lk.same.2.1
    have main : ¬ (st.told.getD 2 0 ≠ 0 ∨ 8 ≤ y.full) := fun b => let ⟨d1, d2, d3⟩ := g3 wd b
      z ⟨d1, d2.imp_right fun e n m => e n (gd n m).1 (List.mem_map_of_mem m), fun e => d3 (al e)⟩
    refine b.elim (fun b => main (.inl b)) fun b => ?_
    split at b
    · next e => exact main (.inl ((g5 wd).1 (al e) (by omega)))
    next e =>
    split at b
    · next u =>
      obtain ⟨d1, d2⟩ := (g5 wd).2 (fun i m => (f5 i m).2 ▸ (hon _ (f5 i m).1).2 (u _ (ln ▸ (f5 i m).1))) (by omega)
      exact z ⟨d1, d2.imp_right fun e n m => e n (gd n m).1 (List.mem_map_of_mem m), fun a => absurd a e⟩
    · exact main (.inr (by omega))

noncomputable def reduceF : (Entry → Lang.Proc) → (Setup → E2E.Head → Nat → Nat → Prop) → (Num → Com) → Prog (Cmd XQ) Threshold.Ans Docket →
    (n k r g : Nat) → KemAdv := reduceG (β := Unit) (fun _ _ _ => .ret ()) fun U => runpinned U
theorem scheme_of (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (H : Holds) (H' : Holds2) (S : Signs) :
    Scheme (β := Unit) Rep (fun _ _ _ => .ret ()) (fun U => runpinned U) 0 (failed (fun _ => codeMachine code) R)
      (fun W c w B => (c.play code R W w B).bind fun r => lookF c w r.2) badF fun _ c w x => ghost Rep' c w x.1.phaseCoord := by
  refine ⟨fun _ _ _ => failed_eq, fun W c w B q n _ h1 h2 => ?_,
      fun _ _ _ _ _ => ghost_budget.mono (by decide), fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩,
      ⟨by decide, fun _ => mild_ret _⟩, fun W U cap np nk cm sm A _ _ a b => pinned_ref codec U cap np nk cm sm _ a b,
      fun W hW E pad Ω L hE hp c w σ t b gs fs u r => ?_⟩
  · exact ((docket_budget hR hS h1 h2).bind fun _ => look_budget _).mono (by omega)
  obtain ⟨G, g1, -, g3⟩ := played hR hL hS hE hp r c (Tie E)
  refine ⟨(), t, b, _, b, rfl, .refl b, rfl, id, fun B => Always.bind ((g3 B).mono fun x k => ?_)⟩
  rcases k with k | ⟨k, l, hs, nd, gd, lk, pr⟩
  · refine (look_fst x.2).mono fun y e z => ?_
    rcases of_decide_eq_true z with z | z | z <;> rw [e] at z
    · rw [k.1] at z; cases z
    · exact absurd (k.2.1.elim (fun a => by rw [a.1]; rfl) fun a => by rw [a]; rfl) z.1
    · exact absurd z.2.2 (silent_safe hW hL g1 k z.2.1 _ _)
  obtain ⟨v, hv⟩ := (verify_noCoin k.pk c.M.nat (x.2.told.drop 516)).gives (oracleOf Ω E pad)
  refine Always.of_gives (look_gives (tied Ω hE hp) (has_facts hs).2.2.2.2.1 hs.req.2.2.2.2.2 x.2 hv) fun z => ?_
  rcases of_decide_eq_true z with z | z | z
  · rw [lk.same.2.2.2.2] at z; cases z
  · obtain a | ⟨D, y, Z, a1, a2, a3, a4⟩ := S _ _ _ _ _ _ l ⟨_, _, _, _, hs⟩
    · exact absurd (lk.same.1 ▸ a) z.1
    · rw [← lk.same.1] at a1
      have := asm_valid (tied Ω hE hp) a2 a3 a4 (rows_full Ω E hp _) (a1 ▸ z.1) hs.req.2.2.2.2.2
      exact absurd (hv.unique (a1 ▸ this)) z.2
  · refine Classical.byContradiction fun n => ?_
    obtain ⟨ca, y, ba, ti⟩ := pr z.2.1 ⟨fun e => n (.inr (.inl ⟨e, e⟩)),
      with_pinned (Classical.byContradiction fun e => n (.inr (.inr ⟨z.1, .inl (decide_eq_true e)⟩))), fun e => n (.inl e)⟩
    exact led_safe H H' hL g1 hs nd gd rfl lk z.2.1 ca ba ti z.2.2
theorem finishes_of (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (H : Holds) (H' : Holds2) (S : Signs) :
    Finishes code R (reduceF code room) := bounded_by hR (scheme_of hR hL hS H H' S)
end Threshold.Moulin.Out
