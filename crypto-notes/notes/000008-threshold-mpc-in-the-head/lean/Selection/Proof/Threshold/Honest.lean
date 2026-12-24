import Selection.Proof.Threshold.Callers
import Selection.Proof.Threshold.Combine
/-! A coordinator that follows the figure obtains the single signer's signature. -/
namespace Selection.Thr
open Faest Protocol Protocol.Sanity
open Faest.Prog hiding pure bind
variable {G : Protocol} {α β σ : Type} {F : G.S.Functions} {f : Prf G} {K : Keys G} {pk : G.S.PK} {w : G.S.Key}
  {p : Plan G} {msg₁ msg₂ : Bits}

def edge (f : Prf G) (K : Keys G) (x : G.MaskInput) (ij : G.Party × G.Party) : G.Word := f.mask (K (.pair ij)) x

theorem sure_masks {x i} (l : List G.Party) {P} :
    Sure F f K P (mapList (β := G.Word) (fun j => ask (S := G.PrfSig) (.mask (.pair (G.pair i j)) x)) l) ↔
      P (l.map fun j => edge f K x (G.pair i j)) := by
  induction l generalizing P with
  | nil => exact Iff.rfl
  | cons j l ih => simp only [mapList, sure_bind, ih]; exact Iff.rfl

/-- How a handler answers the coordinator in a session with this presignature and these coins. The invariant may depend
on the holders that were asked in round 1. -/
structure Serves (F : G.S.Functions) (f : Prf G) (pk : G.S.PK) (p : Plan G) (msg₁ msg₂ : Bits) (pre : G.S.Presig)
    (coins : Vector (Coins G) G.n) (h : Handler G.Api G.PrfSig σ) (I : List G.Party → σ → Prop) : Prop where
  fn : ∀ q s, h (.fn q) s = .query (.fn q) fun a => .pure (a, s)
  skip : ∀ i ∈ G.corrupt, ∀ l s, I l s → I (i :: l) s
  round1 : ∀ K, ∀ i ∈ G.members p.Q, i ∉ G.corrupt → ∀ l s, I l s → Sure F f K (fun r => I (i :: l) r.2 ∧
    r.1 = some (G.answer coins[i] i p.Q (digestOf F pk msg₁)
      (p.known i :: (G.peers p.Q i).map fun j => edge f K (pk, p.sid, p.Q, digestOf F pk msg₁) (G.pair i j))))
    (h (.round1 p.sid i p.Q msg₁ (p.known i)) s)
  round2 : ∀ K, ∀ i ∈ p.R, i ∉ G.corrupt → ∀ l s, I l s → Sure F f K (fun r => I l r.2 ∧
    r.1 = some (G.S.phi (challengeOf F pre.1 pre.2.1 (muOf F msg₂)).2 coins[i].p))
    (h (.round2 p.sid i msg₂ pre.2.1 (G.mac coins[i] pre.2.1 (digestOf F pk msg₁))) s)

theorem sure_each {ι : Type} {h : Handler G.Api G.PrfSig σ} {I : List ι → σ → Prop} {a : ι → Prog G.Api α} {v : ι → α}
    (l : List ι) (hl : ∀ i ∈ l, ∀ d s, I d s → Sure F f K (fun r => I (i :: d) r.2 ∧ r.1 = v i) ((a i).simulate h s)) {d s}
    (hs : I d s) : Sure F f K (fun r => I (l.reverseAux d) r.2 ∧ r.1 = l.map v) ((mapList a l).simulate h s) := by
  induction l generalizing d s with
  | nil => exact ⟨hs, rfl⟩
  | cons i l ih =>
    simp only [mapList, simulate_bind, simulate_pure, sure_bind, sure_pure]
    exact (hl i List.mem_cons_self d s hs).mono fun r hr => (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hr.1).mono
      fun r' hr' => ⟨hr'.1, by rw [hr.2, hr'.2]; rfl⟩

theorem count_members (Q : G.Quorum) : Q.count true = (G.members Q).length := by
  have : Q.toList = (List.finRange G.n).map (Q[·]) := List.ext_getElem (by simp) fun i _ _ => by simp
  rw [members, ← List.countP_eq_length_filter, ← Vector.count_toList, this, List.count, List.countP_map]
  exact List.countP_congr fun _ _ => by simp

theorem fits_quorum (hp : p.Fits) : G.isQuorum p.sid p.Q = true :=
  quorum_iff.2 ⟨count_members p.Q ▸ hp.2.1, fun i hi => hp.2.2.1 i (mem_members.1 hi)⟩

theorem fits_sid (hp : p.Fits) : p.sid.wellFormed = true :=
  decide_eq_true ⟨hp.1, Nat.le_trans hp.2.2.2.2.1 (length_le hp.2.2.2.1 hp.2.2.2.2.2)⟩

theorem sure_given {sid} (l : List G.Party) (v) :
    Sure F f K (fun c => ∀ i : G.Party, i ∉ l → c[i] = v[i]) (G.expandAll pk sid l v) := by
  induction l generalizing v with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    refine (ih _).mono fun c hc i hi => (hc i fun h => hi (List.mem_cons_of_mem _ h)).trans ?_
    exact Vector.getElem_set_ne _ _ fun e => hi (Fin.ext e ▸ List.mem_cons_self)

/-- The output of the functionality. -/
def blob (sid : Sid G) (pre : G.S.Presig) (coins : Vector (Coins G) G.n) (rs : Vector G.Ticket (G.t - 1))
    (rx : Vector G.S.Table (G.t - 1)) : Blob G :=
  ⟨pre.1, sid.signers.map fun i => plus (G.shareOf (G.ticket pre.2.1 coins) rs i) coins[i].s,
    sid.signers.map fun i => plus (G.shareOf pre.2.2 rx i) coins[i].p⟩

theorem ex_fin (pre : G.S.Presig) (μ U) : ex F (G.S.fin pre μ) U = ex F (G.S.others (G.S.enc pre.1 pre.2.1 μ
    (challengeOf F pre.1 pre.2.1 μ).1 (G.S.phi (challengeOf F pre.1 pre.2.1 μ).2 pre.2.2))) U := by
  simp only [Scheme.fin, bind_eq, ex_bind, ex_challenge]

variable (hG : G.Valid) (ht : 0 < G.t) (hp : p.Fits)
include hG

theorem ex_sign (msg U) : ex F (G.sign pk w msg) U =
    ex F (G.S.others (G.S.pre pk w)) fun pre => ex F (G.S.fin pre (muOf F msg)) U := by
  simp only [sign, bind_eq, ex_bind, ex_mu F hG]

omit hG in
theorem mean_presign {sid : Sid G} (hs : sid.wellFormed = true) (given) {C : Vector (Coins G) G.n → Prop}
    (hC : ∀ K, Sure F f K C (G.expandAll pk sid (sid.signers.filter (· ∉ G.corrupt)) given)) {s : State G}
    (new : s.sessions.lookup sid = none) {g : Option (Blob G) × State G → Prog G.PrfSig β} {U} {c : G.S.Presig → Rat}
    (hg : ∀ pre coins rs rx, C coins → Mean F f U (c pre)
      (g (some (blob sid pre coins rs rx), { s with sessions := (sid, pre, coins) :: s.sessions }))) :
    Mean F f U (ex F (G.S.others (G.S.pre pk w)) c) ((G.oracles pk w (.presign sid given) s).bind g) := by
  simp only [oracles, hs, new, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, or_self, ite_false,
    maskedShares, share_eq, bind_eq, pure_eq, bind_assoc', pure_bind']
  exact Mean.sure fun K => (hC K).mono fun coins hc => Mean.call fun pre => Mean.skip fun rs => Mean.skip fun rx =>
    hg pre coins rs rx hc

def Given (given coins : Vector (Coins G) G.n) : Prop := ∀ i ∈ G.corrupt, coins[i] = given[i]

omit hG in
theorem sure_Given {sid : Sid G} (given K) :
    Sure F f K (Given given) (G.expandAll pk sid (sid.signers.filter (· ∉ G.corrupt)) given) :=
  (sure_given _ _).mono fun _ h i hi => h i (by simp [hi])

include ht hp

theorem mean_rounds {h : Handler G.Api G.PrfSig σ} {I : List G.Party → σ → Prop} {pre coins rs rx}
    (S : Serves F f pk p msg₁ msg₂ pre coins h I) (hc : Given p.given coins) {s} (hs : I [] s)
    {g : G.S.Signature × σ → Prog G.PrfSig β} {U c}
    (hg : ∀ x s, I ((G.members p.Q).reverseAux []) s → Mean F f U (c x) (g (x, s))) :
    Mean F f U (ex F (G.S.fin pre (muOf F msg₂)) c)
      (((rounds G p msg₁ msg₂ pk (blob p.sid pre coins rs rx)).simulate h s).bind g) := by
  have hQ := fits_quorum hp
  obtain ⟨-, -, -, hn, hk, hR⟩ := hp
  let P (i j : G.Party) : Bool := i ∉ G.corrupt ∧ j ∉ G.corrupt ∧ j ≠ i
  simp only [rounds, pure_bind', locally, bind_eq, simulate_bind, sim_locally S.fn, bind_assoc']
  refine Mean.sure fun _ => (sure_digest hG).2 (Mean.sure fun K => (sure_each (G.members p.Q)
    (v := fun i => some (G.answer coins[i] i p.Q (digestOf F pk msg₁) (p.known i :: ((G.members p.Q).filter (P i)).map
      fun j => edge f K (pk, p.sid, p.Q, digestOf F pk msg₁) (G.pair i j)))) (fun i hi d s hs => ?_) hs).mono ?_)
  · by_cases e : i ∈ G.corrupt
    · rw [ite_eq_left e, List.filter_eq_nil_iff.2 (by simp [P, e]), hc i e]
      exact ⟨S.skip i e d s hs, rfl⟩
    · rw [ite_eq_right e, simulate_ask (S := G.Api), show (G.members p.Q).filter (P i) = G.peers p.Q i from
        List.filter_congr fun j _ => by simp [P, e]]
      exact S.round1 K i hi e d s hs
  rintro ⟨_, s⟩ ⟨hs, rfl⟩
  have e1 := combine1 hG ht hQ (G.ticket pre.2.1 coins) (coins[·]) rs (digestOf F pk msg₁) p.known
    (M := fun i j => edge f K (pk, p.sid, p.Q, digestOf F pk msg₁) (G.pair i j)) (fun i j => by rw [pair_comm i j])
    (P := P) (fun i j => by simp only [P, decide_eq_decide]; grind) (by simp [P])
  dsimp only [blob]
  generalize ew : List.foldr plus zeros (List.map _ (List.zip _ _)) = tk
  simp only [zip_map_map, Option.getD_some, e1, eval_ticket] at ew
  have ea : (Vector.ofFn fun j : Fin G.S.k => tk[j.val]) = pre.2.1 :=
    vext fun j => by rw [get_ofFn, ← ew, Vector.getElem_append_left j.isLt]; rfl
  have em (i : G.Party) : tk[G.S.k + i.val] = G.mac coins[i] pre.2.1 (digestOf F pk msg₁) := by
    rw [← ew, Vector.getElem_append_right _ (by omega)]; simp
  rw [ea]
  refine Mean.sure fun _ => (sure_mu hG).2 (Mean.sure fun _ => sure_challenge.2 (Mean.sure fun K =>
    (sure_each p.R (I := fun _ => I ((G.members p.Q).reverseAux [])) (d := [])
      (v := fun i => some (G.S.phi (challengeOf F pre.1 pre.2.1 (muOf F msg₂)).2 coins[i].p)) (fun i hi _ s hs => ?_) hs).mono ?_))
  · by_cases e : i ∈ G.corrupt
    · rw [ite_eq_left e, hc i e]; exact ⟨hs, rfl⟩
    · rw [ite_eq_right e, simulate_ask (S := G.Api)]; exact em i ▸ S.round2 K i hi e _ s hs
  rintro ⟨_, s⟩ ⟨hs, rfl⟩
  simp only [zip_map_map, Option.getD_some, combine2 hG ht hn hk hR pre.2.2 (coins[·].p) rx, ex_fin]
  exact Mean.call fun x => hg x s hs

omit ht in
/-- `V` is any property of the votes and of the owner's messages that answers to this request keep. -/
theorem serves (hd : digestOf F pk msg₁ = digestOf F pk msg₂) (pre coins) {V : List (Vote G) → List Bits → Prop}
    (hV : ∀ i l o, V l o → V (⟨p.sid, p.Q, msg₁, i, digestOf F pk msg₁⟩ :: l) o) :
    Serves F f pk p msg₁ msg₂ pre coins (G.oracles pk w)
      fun _ s => s.sessions.lookup p.sid = some (pre, coins) ∧ V s.votes s.owned := by
  have hQ := fits_quorum hp
  refine ⟨fun _ _ => rfl, fun _ _ _ _ h => h, fun K i hi e _ s hs => ?_, fun K i hi e _ s hs => ?_⟩
  · simp only [oracles, hs.1, e, mem_members.1 hi, hQ, not_true_eq_false, or_self, ite_false, bind_eq, pure_eq,
      sure_bind, sure_digest hG, sure_masks, sure_pure, and_true, true_and]
    exact hV _ _ _ hs.2
  · simp only [oracles, hs.1, e, hp.2.2.2.2.2 i hi, not_true_eq_false, or_self, ite_false, bind_eq, pure_eq,
      sure_bind, sure_digest hG, hd, ne_eq, sure_mu hG, sure_challenge, sure_pure, and_true, true_and]
    exact hs.2

theorem mean_plain (hd : digestOf F pk msg₁ = digestOf F pk msg₂) {g : G.S.Signature × State G → Prog G.PrfSig β} {U c}
    (hg : ∀ x s, s.owned = [] → (∀ v ∈ s.votes, v.msg = msg₁ ∧ v.digest = digestOf F pk msg₁) → Mean F f U (c x) (g (x, s))) (d) :
    Mean F f U (ex F (G.sign pk w msg₂) c) (((coordinator G p msg₁ msg₂ d pk).simulate (G.oracles pk w) {}).bind g) := by
  rw [coordinator, simulate_query, bind_assoc', ex_sign hG]
  exact mean_presign (fits_sid hp) _ (sure_Given _) rfl fun pre coins rs rx hc => mean_rounds hG ht hp
    (serves hG hp hd pre coins (V := fun l o => o = [] ∧ ∀ v ∈ l, v.msg = msg₁ ∧ v.digest = digestOf F pk msg₁)
      fun _ _ _ h => ⟨h.1, List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, h.2⟩⟩)
    hc ⟨List.lookup_cons_self, rfl, fun _ h => absurd h List.not_mem_nil⟩ fun x s hs => hg x s hs.2.1 hs.2.2

omit ht hp

theorem ex_correct (msg U) : ex F (correct G msg) U = ex F (G.S.others G.S.gen) fun k =>
    ex F (G.sign k.1 k.2 msg) fun x => ex F (G.S.check k.1 (muOf F msg) x) U := by
  simp only [correct, bind_eq, ex_bind, ex_mu F hG]

theorem ex_wins {pk msg x} {s : State G} (h1 : G.signed s.votes msg = false) (h2 : s.owned = [])
    (h3 : G.singleUse s.votes = true) (U) : ex F (G.wins (pk, (msg, x), s)) U = ex F (G.S.check pk (muOf F msg) x) U := by
  simp only [wins, forged, bind_eq, pure_eq, ex_bind, ex_pure, ex_mu F hG, h1, h2, h3, List.contains_nil, Bool.not_false,
    Bool.and_true]

omit hG in
theorem sure_expand {sid} {c : Coins G} (l : List G.Party) (hl : l = [] ∨ ∀ κ x, f.coins κ x = c) :
    Sure F f K (· = .replicate _ c) (G.expandAll pk sid l (.replicate _ c)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h := hl.resolve_left nofun
    show Sure F f K _ (G.expandAll pk sid l ((Vector.replicate _ c).set i (f.coins _ _)))
    rw [h, Vector.set_replicate_self]; exact ih (.inr h)

end Selection.Thr
