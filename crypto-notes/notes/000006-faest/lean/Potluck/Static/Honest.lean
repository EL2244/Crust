import Potluck.Spec.StaticSanity
import Potluck.Static.Sketch
import Potluck.Checks.Honest
import Potluck.Threshold.Exec
/-! An honest session of the static game gives the single signer's signature, and `t` shares win it. -/
namespace Faest.Static.Sanity
open Prog hiding pure bind
open Checks hiding locally online coordinator thresholdSign thief round1_all round2_all simulate_locally
open Thr (ex val ex_bind ex_pure ex_unif ex_val)
open Group (lazily)
variable {G : Group} {α β : Type} (H : Query → G.C.Ans) (F : Prf G)

def reply (K : KeyName G → G.Seed) : (q : PrfQ G) → (PrfSig G).R q
  | .ro q => H q
  | .coins key x => F.coins (K key) x
  | .mask key x => F.mask (K key) x

/-- Under the keys `K`, every output satisfies `P`. -/
def Sure (K : KeyName G → G.Seed) (P : α → Prop) : Prog (PrfSig G) α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, Sure K P (k i)
  | .query q k => Sure K P (k (reply H F K q))

/-- `f` of the output has mean `c`, whatever keys were drawn before. -/
def Mean (f : α → Rat) (c : Rat) (p : Prog (PrfSig G) α) : Prop :=
  ∀ ring, ex H (p.simulate (realPrf F) ring) (fun r => f r.1) = c

variable {H F} {K : KeyName G → G.Seed} {P : α → Prop} {Q : β → Prop}

theorem sure_pure {a} : Sure H F K P (.pure a) ↔ P a := Iff.rfl
theorem sure_bind {p} {g : α → Prog (PrfSig G) β} :
    Sure H F K Q (p.bind g) ↔ Sure H F K (fun a => Sure H F K Q (g a)) p := by
  induction p with
  | pure a => exact Iff.rfl
  | unif n k ih => exact forall_congr' ih
  | query q k ih => exact ih _
theorem sure_all {p} (h : ∀ a, P a) : Sure H F K P p := by
  induction p with
  | pure a => exact h a
  | unif n k ih => exact ih
  | query q k ih => exact ih _
theorem sure_hashing {p : Prog G.C.O α} (h : NoCoin p) : Sure H F K P (hashing p) ↔ P (val H p) := by
  induction p with
  | pure a => exact Iff.rfl
  | unif n k _ => exact False.elim h
  | query q k ih => exact ih (H q) (h _)
theorem sure_digest {pk msg} {P} : Sure H F K P (hashing (G.C.digest pk msg)) ↔ P (val H (G.C.digest pk msg)) :=
  sure_hashing (Thr.noCoin_digest G.C pk msg)
theorem sure_challenge {c a mu} {P} : Sure H F K P (hashing (G.C.challenge c a mu)) ↔ P (val H (G.C.challenge c a mu)) :=
  sure_hashing (Thr.noCoin_challenge G.C c a mu)

theorem dice_ex {p : Prog G.C.O α} (h : Dice P p) {f c} (hf : ∀ a, P a → f a = c) : ex H p f = c := by
  induction p with
  | pure a => exact hf a h
  | unif n k ih => rw [ex_unif, avg_congr fun i => ih i (h i), avg_const]
  | query q k _ => exact False.elim h

theorem Mean.of_sure {f : α → Rat} {c p} (h : ∀ K, Sure H F K (f · = c) p) : Mean H F f c p := fun ring => by
  replace h (K) (_ : Agrees K ring) := h K
  induction p generalizing ring with
  | pure a => exact h (fun x => (ring.lookup x).getD 0) fun _ _ e => by simp only [e, Option.getD_some]
  | unif n k ih => rw [simulate_unif, ex_unif, avg_congr fun i => ih i ring fun K hK => h K hK i, avg_const]
  | query q k ih =>
    cases q with
    | ro q => exact ih (H q) ring h
    | _ key x =>
      simp only [simulate_query, realPrf, bind_eq, pure_eq, ex_bind, ex_pure]
      exact dice_ex (dice_lazily (noQ_bits _) key ring) fun r hr => ih _ _ fun K hK => by
        rw [(hr K hK).2]; exact h K (hr K hK).1

theorem Mean.dice {p : Prog (PrfSig G) α} {g : α → Prog (PrfSig G) β} {f c} (h : Dice P p)
    (hg : ∀ a, P a → Mean H F f c (g a)) : Mean H F f c (p.bind g) := fun ring => by
  induction p with
  | pure a => exact hg a h ring
  | unif n k ih => rw [unif_bind, simulate_unif, ex_unif, avg_congr fun i => ih i (h i), avg_const]
  | query q k _ => exact False.elim h

theorem Mean.hashing {p : Prog G.C.O α} {g : α → Prog (PrfSig G) β} {f c} (hg : ∀ a, Mean H F f (c a) (g a)) :
    Mean H F f (ex H p c) ((hashing p).bind g) := fun ring => by
  rw [simulate_bind, Static.hashing, simulate_lift_fwd (S := PrfSig G) (g := fun q => ask (S := PrfSig G) (.ro q))
    (h := realPrf F) (s := ring) (fun _ => rfl) p]
  simp only [ex_bind, ex_pure]
  exact congrArg _ (funext fun a => hg a ring)

theorem Mean.ex_eq {f : α → Rat} {c p} (h : Mean H F f c p) : ex H (withPrf F p) f = c := by
  simp only [withPrf, bind_eq, pure_eq, ex_bind, ex_pure]; exact h []

variable {E : Setup G} {k : G.C.Key} {pk : PK G.C.P} {lbl : G.C.Mu} {share : G.Party → G.Triple} {sid : G.Sid}
  {pre : G.C.Presig} {coins : Vector G.Coins G.n} {msg : Bits} {mu : G.C.Mu}

theorem simulate_locally (p : Prog G.C.O α) (s) :
    (locally p).simulate (oracles E k pk lbl share) s = (hashing p).bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n c ih => exact congrArg (Prog.unif n) (funext ih)
  | query q c ih => exact congrArg (Prog.query (S := PrfSig G) (.ro q)) (funext ih)

def edge (F : Prf G) (K : KeyName G → G.Seed) (E : Setup G) (lbl : G.C.Mu) (r : G.Request) (ij : G.Party × G.Party) : G.Word :=
  F.mask (K (E.pairLabel r.sid, [ij.1, ij.2])) (lbl, r, ij)

theorem sure_masks {r i} (l : List G.Party) {P} :
    Sure H F K P (mapList (fun j => pairMask E lbl r (G.pair i j)) l) ↔ P (l.map fun j => edge F K E lbl r (G.pair i j)) := by
  induction l generalizing P with
  | nil => exact Iff.rfl
  | cons j l ih => simp only [mapList, sure_bind, ih]; exact Iff.rfl

theorem round1_zero (c : G.Coins) (i U mu ms) : G.round1 c i U mu (.replicate _ 0 :: ms) = G.round1 c i U mu ms :=
  Vector.ext fun j hj => by rw [round1_get, round1_get, total_cons, Vector.getElem_replicate, GF.zero_add]

theorem round1_all (hmu : val H (G.C.digest pk msg) = mu) {U} (hU : G.isQuorum sid U = true) (l : List G.Party) (s : State G)
    (hs : s.sessions.lookup sid = some (pre, coins)) (hl : ∀ i ∈ l, i ∉ E.corrupt ∧ U[i] = true)
    (hv : ∀ v ∈ s.votes, v.req.mu = mu) {P}
    (h : ∀ s' : State G, s'.sessions.lookup sid = some (pre, coins) → P (l.map fun i =>
      some (G.round1 coins[i] i U mu ((E.peers U i).map fun j => edge F K E lbl ⟨sid, U, mu⟩ (G.pair i j))), s')) :
    Sure H F K P ((mapList (β := Option G.Word) (fun i => ask (S := Api G) (.round1 sid i U msg (.replicate _ 0))) l).simulate
      (oracles E k pk lbl share) s) := by
  induction l generalizing s P with
  | nil => exact h s hs
  | cons i l ih =>
    obtain ⟨hc, hi⟩ := hl i List.mem_cons_self
    simp only [mapList, simulate_bind, simulate_pure]
    rw [simulate_ask (S := Api G)]
    simp only [oracles, hs, hc, hi, hU, not_true_eq_false, or_self, ite_false, bind_eq, pure_eq, sure_bind, sure_digest, hmu]
    rw [ite_eq_right (by
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact fun ⟨_, v, h, _, _, h2⟩ => h2 (hv v h))]
    simp only [sure_bind, sure_masks, sure_pure, round1_zero]
    exact ih { s with votes := ⟨⟨sid, U, mu⟩, i, msg⟩ :: s.votes } hs (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      (List.forall_mem_cons.2 ⟨rfl, hv⟩) h

theorem round2_all {found} (hmu : val H (G.C.digest pk msg) = mu) (hf : val H (G.C.challenge pre.pub.ch2 pre.a mu) = found)
    {s : State G} (hs : s.sessions.lookup sid = some (pre, coins)) (l : List G.Party)
    (hl : ∀ i ∈ l, ¬(i ∈ E.corrupt ∨ i ∉ sid.signers)) {P}
    (h : P (l.map fun i => found.elim Group.Reply.noCounter fun c => .pads c ((E.code sid).release c.1 coins[i].pad), s)) :
    Sure H F K P ((mapList (β := G.Reply) (fun i => ask (S := Api G) (.round2 sid i msg pre.a (G.mac coins[i] pre.a mu))) l).simulate
      (oracles E k pk lbl share) s) := by
  induction l generalizing P with
  | nil => exact h
  | cons i l ih =>
    simp only [mapList, simulate_bind, simulate_pure]
    rw [simulate_ask (S := Api G)]
    simp only [oracles, hs, ite_eq_right (hl i List.mem_cons_self), bind_eq, pure_eq, sure_bind, sure_digest, hmu, ne_eq,
      not_true_eq_false, ite_false, sure_challenge, hf, sure_pure]
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h

theorem sure_online (hI : Interp G) (ht : 0 < G.t) {p : Plan G} (hp : p.Valid) (hcode : E.code p.sid = .table G) (rs rk) {s : State G}
    (hs : s.sessions.lookup p.sid = some (pre, coins)) (hv : s.votes = [])
    (hc : ∀ i ∈ p.sid.first.toList ++ G.members p.Q ++ p.R, i ∉ E.corrupt) {P}
    (h : ∀ s', P (val H (G.C.finish pre (val H (G.C.digest pk msg))), s')) :
    Sure H F K P ((online pk p (G.blob p.sid pre coins rs rk) msg).simulate (oracles E k pk lbl share) s) := by
  obtain ⟨-, hQ, hR⟩ := hp
  simp only [online, bind_eq, pure_eq, simulate_bind, simulate_locally, simulate_pure, sure_bind, sure_pure, sure_digest]
  simp only [Ctx.finish, bind_eq, pure_eq, Thr.val_bind, Thr.val_pure] at h
  generalize hmu : val H (G.C.digest pk msg) = mu at h ⊢
  refine round1_all hmu hQ (G.members p.Q) s hs (fun i hi => ⟨hc i (by simp [hi]), (List.mem_filter.1 hi).2⟩)
    (by simp [hv]) fun s' hs' => ?_
  have hpe : E.peers p.Q = fun i => (G.members p.Q).filter (· ≠ i) := funext fun i =>
    List.filter_congr fun j hj => by simp [hc j (by simp [hj])]
  have hw (j) (hj : j < 7 + G.n) := combine1_eq hI hQ pre coins rs rk mu
    (M := fun i j => edge F K E lbl ⟨p.sid, p.Q, mu⟩ (G.pair i j)) (fun i j => by simp only [pair_comm i j]) hj
  rw [hpe]
  dsimp only at hw ⊢
  generalize ew : combine1 G p.sid (G.blob p.sid pre coins rs rk) mu (G.members p.Q) _ = w
  replace hw (j) (hj : j < 7 + G.n) := (congrFun ew j).symm.trans (hw j hj)
  clear ew
  have ea : (Vector.ofFn fun j : Fin 7 => w j) = pre.a :=
    Vector.ext fun j hj => by rw [Vector.getElem_ofFn, hw _ (Nat.lt_add_right _ hj), ticket_a _ _ _ hj]
  have em : (fun i : G.Party => (ask (S := Api G) (.round2 p.sid i msg pre.a (w (7 + i))) : Prog _ G.Reply)) =
      fun i => ask (S := Api G) (.round2 p.sid i msg pre.a (G.mac coins[i] pre.a mu)) :=
    funext fun i => by rw [(hw _ (Nat.add_lt_add_left i.isLt _)).trans (ticket_mac ..)]
  rw [ea, show (G.blob p.sid pre coins rs rk).pub = pre.pub from rfl, em]
  generalize hf : val H (G.C.challenge pre.pub.ch2 pre.a mu) = found at h ⊢
  refine round2_all hmu hf hs' p.R (fun i hi => not_or.2 ⟨hc i (by simp [hi]), fun h => h (hR.2.2 i hi)⟩) ?_
  clear hf
  cases found with
  | none =>
    have e : (p.R.map fun _ => (.noCounter : G.Reply)).head?.bind foundIn = none := by cases p.R <;> rfl
    simp only [Option.elim, e]; exact h _
  | some x =>
    have e : (p.R.map fun i => (.pads x (G.select coins[i].pad x.1) : G.Reply)).head?.bind foundIn = some x := by
      have := Nat.lt_of_lt_of_le ht hR.2.1
      cases e : p.R with
      | nil => simp [e] at this
      | cons => rfl
    simp only [Option.map_some, Option.elim, hcode, Sketch.table_release, combine2_eq hI hR, e]; exact h _

theorem ex_thresholdSign (hI : Interp G) (ht : 0 < G.t) {p : Plan G} (hp : p.Valid) (hcode : E.code p.sid = .table G)
    (hc : ∀ i ∈ p.sid.first.toList ++ G.members p.Q ++ p.R, i ∉ E.corrupt) (f) :
    ex H (thresholdSign E F p k pk lbl msg) f = ex H (lateSign G.C k pk msg) f := by
  refine Mean.ex_eq (Mean.dice (dice_deal _) ?_)
  rintro share ⟨ξ, r, rfl⟩
  have hh (o : G.Slot) : p.sid.first[o] ∉ E.corrupt := hc _ (by simp)
  have hn := (of_decide_eq_true hp.1).1
  have h0 (ω : G.K) : ω * (ξ ^ 3 + ξ * ⟨k⟩ + ξ ^ 3 + ξ * ⟨k⟩) = 0 := by rw [GF.add_assoc, GF.add_self, GF.mul_zero]
  rw [coordinator, simulate_query]
  simp only [oracles, hn, hh, not_true_eq_false, ite_false, interpolate_eq hI _ _ hn, bind_eq, pure_eq, bind_assoc', pure_bind']
  refine Mean.dice noQ_random fun ω _ => ?_
  rw [ite_eq_left (by exact h0 ω), simulate_query]
  simp only [oracles, hp.1, List.lookup_nil, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, or_self, ite_false,
    List.nil_append, List.getD_cons_zero, maskedShares, bind_eq, pure_eq, bind_assoc', pure_bind', lateSign, ex_bind, hcode]
  refine Mean.hashing fun pre => Mean.of_sure fun K => ?_
  simp only [sure_bind, sure_pure]
  refine sure_all fun coins => sure_all fun rs => sure_all fun rk => sure_all fun _ => ?_
  refine sure_online (pre := pre) (coins := coins) hI ht hp hcode rs rk List.lookup_cons_self rfl hc fun _ => ?_
  rw [ex_val H (Thr.noCoin_digest G.C pk msg), ex_val H (Thr.noCoin_finish G.C pre _)]

theorem thief_eq (hI : Interp G) {v : Vector G.Party G.t} (hn : v.toList.Nodup) (hc : ∀ i ∈ v.toList, i ∈ E.corrupt) (strong) :
    probWith H (game E F strong (thief v)) = probWith H (do
      let (k, pk) ← G.C.keyGen
      let σ ← G.C.sign' k pk [] 0
      G.C.verifyBits' pk [] ((σ.map Signature.toBits).getD [])) := by
  rw [Thr.probWith_eq, Thr.probWith_eq]
  refine Mean.ex_eq ?_
  have hh (o : G.Slot) : v[o] ∈ E.corrupt := hc _ (by simp)
  have one (pk σ) : hashing (mapList (G.C.verifyBits' pk []) [σ]) = (hashing (G.C.verifyBits' pk [] σ)).bind fun b => .pure [b] := by
    simp only [mapList, hashing, lift_bind, lift_pure, pure_bind']
  simp only [experiment, play, thief, bind_eq, pure_eq, simulate_bind, simulate_locally, simulate_pure, bind_assoc', pure_bind',
    ex_bind, Setup.leak, hh, ite_true, Option.getD_some, one]
  rw [show G.C.keyGen (S := PrfSig G) = hashing G.C.keyGen from rfl]
  refine Mean.hashing fun kp => ?_
  rw [← expect_const (Thr.under H (G.C.label kp.2)) (ex H _ _)]
  refine Mean.hashing (p := G.C.label kp.2) fun _ => Mean.dice (dice_deal _) fun share ⟨ξ, r, e⟩ => ?_
  have : (G.interpolate v fun p => share v[p])[0].val = kp.1 := by rw [e, interpolate_eq hI _ _ hn]; rfl
  rw [this]
  refine Mean.hashing fun σ => Mean.hashing fun b _ => ?_
  simp [Group.timesSigned, Group.singleUse, Group.complete]

end Faest.Static.Sanity
