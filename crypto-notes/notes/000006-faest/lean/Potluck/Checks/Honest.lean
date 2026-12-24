import Potluck.Checks.Basic
import Potluck.Checks.Combine
/-! An honest session gives the single signer's signature. -/
namespace Faest.Checks
open Prog hiding pure bind
open Ctx Group
variable {G : Group} {C : Ctx} {S : Sig} {α β : Type}

theorem noCoin_h (t inp n) : NoCoin (C.hash t inp n) := fun _ => trivial

theorem noCoin_search (ch2 : C.Ch2) (a : List C.K) (mu) (fuel ctr : Nat) : NoCoin (C.grind' ch2 a mu fuel ctr) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    rw [grind']
    refine NoCoin.bind (fun _ => trivial) fun _ => ?_
    split
    · trivial
    · exact ih _

theorem noCoin_chal (ch2 : C.Ch2) (a mu) : NoCoin (C.challenge ch2 a mu) := by
  unfold challenge; exact noCoin_search ..

/-- The program asks only what `c` holds, and its outputs satisfy `P`. -/
def Known {m} (c : Cache m) (P : α → Prop) (p : Prog (RO m) α) : Prop :=
  ∀ f x, (∀ a, P a → f (a, c) = x) → wp p c f = x

section
variable {m : Nat} {c : Cache m} {P : α → Prop} {Q : β → Prop} {p : Prog (RO m) α} {g : α → Prog (RO m) β}
theorem Known.pure {a} (h : P a) : Known c P (.pure a) := fun _ _ hf => hf a h
theorem Known.bind (h : Known c P p) (hg : ∀ a, P a → Known c Q (g a)) : Known c Q (p.bind g) := fun f x hf => by
  rw [wp_bind]; exact h _ _ fun a ha => hg a ha f x hf
theorem Known.cached {a} (h : evalIn c p = some a) (hg : Known c Q (g a)) : Known c Q (p.bind g) := fun f x hf => by
  rw [wp_bind, wp_of_evalIn h]; exact hg f x hf
theorem Dice.known (h : Dice P p) : Known c P p := fun _ _ hf => h.wp_eq hf
end

/-- `M` extends the table. -/
def Agrees [BEq α] (M : α → β) (tb : List (α × β)) : Prop := ∀ x w, tb.lookup x = some w → M x = w

theorem dice_lazily [BEq α] [LawfulBEq α] {draw : Prog S β} (h : NoQ draw) (x : α) (tb) :
    Dice (fun r => ∀ M, Agrees M r.2 → Agrees M tb ∧ r.1 = M x) (lazily draw x tb) := by
  unfold lazily; split
  · next b e => exact fun M hM => ⟨hM, (hM _ _ e).symm⟩
  · next e =>
    refine h.bind fun b _ M hM => ⟨fun y w hy => hM y w ?_, (hM _ _ List.lookup_cons_self).symm⟩
    have : (y == x) = false := beq_eq_false_iff_ne.2 fun h => by rw [h, e] at hy; cases hy
    rw [List.lookup_cons, this]; exact hy

theorem dice_masksOf (keys r i) (l : List G.Party) (tb) :
    Dice (S := S) (fun o => ∀ M, Agrees M o.2 → Agrees M tb ∧ o.1 = l.map fun j => M (r, G.pair i j, G.pairKey keys i j))
      (G.masksOf keys r i l tb) := by
  induction l generalizing tb with
  | nil => exact fun M hM => ⟨hM, rfl⟩
  | cons j l ih =>
    rw [masksOf]
    refine (dice_lazily (noQ_vec noQ_random _) _ _).bind fun a ha => (ih _).bind fun b hb M hM => ?_
    obtain ⟨h1, h2⟩ := hb M hM
    obtain ⟨h3, h4⟩ := ha M h1
    exact ⟨h3, by rw [List.map_cons, ← h2, ← h4]⟩

theorem pair_comm (i j : G.Party) : G.pair i j = G.pair j i := by
  simp only [Group.pair, Fin.le_def]
  split <;> split <;> first | rfl | (rw [show i = j from Fin.ext (by omega)])

theorem simulate_locally (k pk share keys) (p : Prog G.C.O α) (s) :
    (locally G p).simulate (G.oracles k pk share keys) s = p.bind fun a => .pure (a, s) :=
  simulate_lift_fwd (fun _ => rfl) p

section
variable {k : G.C.Key} {pk : PK G.C.P} {share : G.Party → G.Triple} {keys : G.PairKeys} {sid : G.Sid}
  {pre : G.C.Presig} {coins : Vector G.Coins G.n} {msg : Bits} {mu : G.C.Mu} {c : Cache G.C.P.M}

theorem round1_all (hmu : evalIn c (G.C.digest pk msg) = some mu) {Q} (hQ : G.isQuorum sid Q = true)
    (l : List G.Party) (s : G.State) (hs : s.sessions.lookup sid = some (pre, coins))
    (hl : ∀ i ∈ l, i ∉ s.corrupt ∧ Q[i] = true) (hv : ∀ v ∈ s.votes, v.req.sid = sid → v.req.mu = mu) :
    Known c (fun o => o.2.sessions = s.sessions ∧ o.2.corrupt = s.corrupt ∧
        ∀ M, Agrees M o.2.maskTable → Agrees M s.maskTable ∧ o.1 = l.map fun i => some (G.round1 coins[i] i Q mu
          (((G.members Q).filter (· ≠ i)).map fun j => M (⟨sid, Q, mu⟩, G.pair i j, G.pairKey keys i j))))
      ((mapList (β := Option G.Word) (fun i => ask (S := G.Api) (.round1 sid i Q msg)) l).simulate
        (G.oracles k pk share keys) s) := by
  induction l generalizing s with
  | nil => exact Known.pure ⟨rfl, rfl, fun _ hM => ⟨hM, rfl⟩⟩
  | cons i l ih =>
    obtain ⟨hc, hi⟩ := hl i List.mem_cons_self
    simp only [mapList, simulate_bind, simulate_pure]
    rw [simulate_ask (S := G.Api)]
    simp only [oracles, hs, hc, hi, hQ, not_true_eq_false, or_self, ite_false, bind_eq, pure_eq, bind_assoc']
    refine Known.cached hmu ?_
    rw [ite_eq_right (by
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact fun ⟨_, v, h, h1, _, h2⟩ => h2 (hv v h h1))]
    simp only [bind_assoc', pure_bind']
    refine (dice_masksOf _ _ _ _ _).known.bind fun a ha => ?_
    refine (ih { s with maskTable := a.2, votes := ⟨⟨sid, Q, mu⟩, i, msg⟩ :: s.votes } hs
      (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.forall_mem_cons.2 ⟨fun _ => rfl, hv⟩)).bind
      fun b hb => Known.pure ⟨hb.1, hb.2.1, fun M hM => ?_⟩
    obtain ⟨h1, h2⟩ := hb.2.2 M hM
    obtain ⟨h3, h4⟩ := ha M h1
    exact ⟨h3, by rw [List.map_cons, ← h2, ← h4]⟩

def answer (G : Group) (cn : G.Coins) : Option (G.C.Key × BitVec 32) → G.Reply
  | none => .noCounter
  | some x => .pads x (G.select cn.pad x.1)

theorem round2_all {found} (hmu : evalIn c (G.C.digest pk msg) = some mu)
    (hf : evalIn c (G.C.challenge pre.pub.ch2 pre.a mu) = some found) {s : G.State}
    (hs : s.sessions.lookup sid = some (pre, coins)) {m : G.Party → G.K} (hm : ∀ i, m i = G.mac coins[i] pre.a mu)
    (l : List G.Party) (hl : ∀ i ∈ l, ¬(i ∈ s.corrupt ∨ i ∉ sid.signers)) :
    evalIn c ((mapList (β := G.Reply) (fun i => ask (S := G.Api) (.round2 sid i msg pre.a (m i))) l).simulate
        (G.oracles k pk share keys) s) = some (l.map fun i => answer G coins[i] found, s) := by
  have r2 (i) : evalIn c (G.round2 coins[i] pre.pub.ch2 mu pre.a (m i)) = some (answer G coins[i] found) := by
    unfold Group.round2
    rw [ite_eq_right (fun h => h (hm i)), bind_eq, evalIn_bind, hf]
    cases found <;> rfl
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [mapList, simulate_bind, simulate_pure]
    rw [simulate_ask (S := G.Api)]
    simp only [oracles, hs, ite_eq_right (hl i List.mem_cons_self), bind_eq, pure_eq, evalIn_bind, hmu, r2,
      Option.bind_some, evalIn_pure, ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons]

theorem wp_online (hI : Interp G) {p : Plan G} (hp : p.Valid) {rs rk} (s : G.State)
    (hs : s.sessions.lookup p.sid = some (pre, coins)) (hv : ∀ v ∈ s.votes, v.req.sid ≠ p.sid)
    (hc : ∀ i ∈ p.sid.first.toList ++ G.members p.Q ++ p.R, i ∉ s.corrupt) (f) :
    wp ((online G pk p (G.blob p.sid pre coins rs rk) msg).simulate (G.oracles k pk share keys) s) c
        (fun r => f (r.1.1, r.2)) = wp (G.C.digest pk msg) c fun r => wp (G.C.finish pre r.1) r.2 f := by
  obtain ⟨-, hQ, hR⟩ := hp
  unfold online finish
  simp only [bind_eq, pure_eq, simulate_bind, simulate_locally, simulate_pure, wp_bind, wp_pure]
  refine wp_congr_on (run_evalIn (p := G.C.digest pk msg) (noCoin_h _ _ _) c) ?_
  rintro ⟨mu, c⟩ hmu
  refine round1_all hmu hQ (G.members p.Q) s hs (fun i hi => ⟨hc i (by simp [hi]), (List.mem_filter.1 hi).2⟩)
    (fun v h e => absurd e (hv v h)) _ _ ?_
  rintro ⟨ys, s'⟩ ⟨e1, e2, hM⟩
  dsimp only at e1 e2 hM hmu ⊢
  have hw (j) (hj : j < 7 + G.n) : combine1 G p.sid (G.blob p.sid pre coins rs rk) mu (G.members p.Q) ys j =
      (G.eval (G.ticket pre.a coins) mu)[j] := by
    obtain ⟨M, h⟩ : ∃ M, Agrees M s'.maskTable :=
      ⟨fun x => (s'.maskTable.lookup x).getD default, fun _ _ e => by simp only [e, Option.getD_some]⟩
    rw [(hM M h).2]
    exact combine1_eq hI hQ pre coins rs rk mu (M := fun i j => M (⟨p.sid, p.Q, mu⟩, G.pair i j, G.pairKey keys i j))
      (fun i j => by simp only [pairKey, pair_comm i j]) hj
  generalize combine1 G p.sid (G.blob p.sid pre coins rs rk) mu (G.members p.Q) ys = w at hw
  have ea : (Vector.ofFn fun j : Fin 7 => w j) = pre.a :=
    Vector.ext fun j hj => by rw [Vector.getElem_ofFn, hw _ (Nat.lt_add_right _ hj), ticket_a _ _ _ hj]
  rw [ea, show (G.blob p.sid pre coins rs rk).pub = pre.pub from rfl]
  refine wp_congr_on ((run_evalIn (noCoin_chal pre.pub.ch2 pre.a mu) c).and (run_suffix _ c)) ?_
  rintro ⟨found, c'⟩ ⟨hf, -, hx⟩
  rw [wp_of_evalIn (round2_all (evalIn_ext hx hmu).1 hf (e1 ▸ hs) (m := fun i => w (7 + i))
    (fun i => (hw _ (Nat.add_lt_add_left i.isLt _)).trans (ticket_mac ..)) p.R
    fun i hi => not_or.2 ⟨e2 ▸ hc i (by simp [hi]), fun h => h (hR.2.2 i hi)⟩)]
  clear hf hx
  cases found with
  | none => rfl
  | some x => simp only [Option.map_some, answer, combine2_eq hI hR]

end

theorem noQ_coins : NoQ (G.randomCoins : Prog S _) :=
  (noQ_vec noQ_random _).bind fun _ _ => (noQ_vec noQ_random _).bind fun _ _ => noQ_random.bind fun _ _ =>
    (noQ_vec noQ_random _).bind fun _ _ => trivial

theorem noQ_expandAll (sid κ) (l : List G.Party) (coins tb) : NoQ (G.expandAll sid κ l coins tb : Prog S _) := by
  induction l generalizing coins tb with
  | nil => trivial
  | cons p l ih => rw [expandAll]; exact (dice_lazily noQ_coins _ _).bind fun _ _ => ih _ _

theorem dice_deal (k) : Dice (S := S) (fun share => ∃ ξ r, share = G.shareOf #v[k, ξ, ξ ^ 3 + ξ * k] r) (G.deal k) :=
  noQ_random.bind fun ξ _ => (noQ_vec (noQ_vec noQ_random _) _).bind fun r _ => ⟨ξ, r, rfl⟩

theorem noQ_keys (a b n) : NoQ (vec (vec (bits n) a) b : Prog S _) := noQ_vec (noQ_vec (noQ_bits _) _) _

theorem wp_thresholdSign (hI : Interp G) {s} {p : Plan G} (hp : p.Valid) (hu : p.Fresh s) (k pk msg c f) :
    wp (thresholdSign G s p k pk msg) c f = wp (lateSign G.C k pk msg) c f := by
  obtain ⟨hs, hv, hc⟩ := hu
  unfold thresholdSign
  simp only [bind_eq, pure_eq, wp_bind, wp_pure]
  refine (dice_deal _).wp_eq ?_
  rintro share ⟨ξ, r, rfl⟩
  refine (noQ_keys _ _ _).wp_eq fun keys _ => ?_
  have hh (o : G.Slot) : p.sid.first[o] ∉ s.corrupt := hc _ (by simp)
  have h0 (ω : G.K) : ω * (ξ ^ 3 + ξ * ⟨k⟩ + ξ ^ 3 + ξ * ⟨k⟩) = 0 := by
    rw [GF.add_assoc, GF.add_self, GF.mul_zero]
  unfold coordinator
  simp only [bind_eq, simulate_bind]
  rw [simulate_ask (S := G.Api)]
  simp only [oracles, hs, hp.1, not_true_eq_false, or_self, ite_false, hh,
    interpolate_eq hI _ _ (of_decide_eq_true hp.1).1, bind_eq, pure_eq, wp_bind]
  refine (noQ_vec (noQ_bits _) _).wp_eq fun κ _ => (noQ_expandAll _ _ _ _ _).wp_eq fun ct _ => noQ_random.wp_eq fun ω _ => ?_
  dsimp only
  rw [ite_eq_right (by exact fun h => h (h0 ω))]
  simp only [lateSign, bind_eq, wp_bind, wp_pure]
  refine wp_congr_on (P := fun _ => True) (all_of_forall (fun _ => trivial) _) fun r _ => ?_
  refine (noQ_vec (noQ_vec noQ_random _) _).wp_eq fun rs _ => (noQ_vec (noQ_vec noQ_random _) _).wp_eq fun rk _ => ?_
  refine wp_online hI hp _ ?_ ?_ ?_ f
  · exact List.lookup_cons_self
  · exact hv
  · exact hc

end Faest.Checks
