import GyreHelped.Links.Witness.PlayLift
import GyreHelped.Links.Witness.PlayBatch
import GyreHelped.Links.Witness.PlayCount
import GyreHelped.Links.Proof.Flatten
import GyreHelped.Engine.Witness.RunWin
/-! # The game on real links can be played

With no corrupt party and for every KEM, hash and ExpandA, lists of moves take the parties through the three steps of the links,
a key generation, a signing batch, a hand-off, the takes and round 1, each with a positive chance. The path delivers each
ciphertext as it was sent and runs on a table whose MACs and digests are zero, where a holder of setting B stores a key on
empty lists. So it shows that no rule of the parties' code stops a run, and not that the stored key is right; `GyreHelped.Links.Witness.PlayRelay` shows on every table that a relayed MAC passes and a false one
fails. -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Witness (offNode zeroFix KeyMade BatchMade firstRid Leads)
open Gyre.Circuit (KeyDraw)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {X : Stage p L κ S} {u : Both p L κ} {I : Engine.State p L}

theorem keys_le (h1 : p.runs = 1) (hI : Reached X.H X.E X.sl X.ω I) : I.keys.length ≤ p.M + p.N ∧ ∀ w ∈ I.keys, w.run = X.r := by
  have one (a b : Run p) : a = b := Fin.ext (by have := a.2; have := b.2; omega)
  refine ⟨?_, fun _ _ => one ..⟩
  simpa using Fintype.card_le_of_injective (fun n : Fin I.keys.length => I.keys[n].party) fun a b e =>
    Fin.ext ((Reached.core hI).uniq _ _ _ _ (List.getElem?_eq_getElem a.2) (List.getElem?_eq_getElem b.2) e (one ..))
theorem Lift.keyOf (h : Lift X u I) (hI : Reached X.H X.E X.sl X.ω I) (r) : u.1.keyOf X.E r = keyOf X.E X.ω I r := by
  have e (j : Fin p.M) : ((u.1.keyProc (.inl j) r).bind fun x =>
      (lastOut (fun W => (keyBatch1 x.table x.core j W).run (W.drop 2)) x.core.view).join) = batch1Out X.ω I j r := by
    unfold batch1Out
    cases hw : I.keyProc (.inl j) r with
    | none => rw [show u.1.keyProc (.inl j) r = none from (h.keys.find fun _ _ k => by rw [k.core.1, k.core.2.1]).2 hw]; rfl
    | some w =>
      obtain ⟨x, hx, k⟩ := h.keyProc hw
      rw [hx, Option.bind_some, Option.bind_some, k.core.2.2.1]
      refine congrArg Option.join (findSome_congr fun W hW => ?_)
      dsimp only
      rw [(key_plan X.good X.E X.sl X.ok k.alike k.rid k.own ((Reached.core hI).keyProc hw).counted
        (takesIn_mono ((List.mem_inits _ _).1 hW))).2 j (keyProc_mem hw).2.1]
  simp only [State.keyOf, Engine.keyOf, e]
theorem Lift.holderKey (h : Lift X u I) (hI : Reached X.H X.E X.sl X.ω I) {i r} (hk : (holderKey X.E X.sl X.ω I i r).isSome) :
    (u.1.holderKey X.E X.sl i r).isSome ∧ Up u.2 r (.inr i) := by
  unfold Engine.holderKey at hk
  unfold State.holderKey
  dsimp only at hk
  split_ifs at hk ⊢ with A lt
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hk)
    obtain ⟨⟨kid, e⟩, l, k, up⟩ := h.helperKey hI ho
    exact ⟨by rw [e]; rfl, l, k, by rw [← party_keyDealer, keyDealer, dif_pos ⟨A, lt⟩]; exact up⟩
  · cases hk
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_of_isSome_bind hk)
    have := find_map_eq' h.accepted (fun y => y.1 = i ∧ y.2 = r)
    rw [hy] at this
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 this
    have q := List.find?_some he
    simp only [decide_eq_true_eq] at q
    exact ⟨by rw [he]; rfl, q.1 ▸ q.2 ▸ h.held e (List.mem_of_find?_eq_some he)⟩

section After
variable {s : State p L} {B : Wires p L κ}
theorem handoff_goes {n x a v outs k} {rq : Request p} (hx : s.batches[n]? = some x) (ha : x.core.party = .inl a) (hr : x.rid = some v)
    (hp : x.signAt X.E x.core.view = .pass outs) (hk : s.helperKey X.E X.sl a x.core.run = some k) (up : Up B x.core.run (.inl a))
    (c : rq.Rules ∧ a ∈ rq.senders ∧ ∀ g ∈ rq.groups, g < x.core.task.val ∧ (n, g) ∉ s.spent) :
    Goes X (s, B) ({ s with spent := s.spent ++ rq.groups.map (n, ·) }, B) := by
  refine .one (.handoff n rq) ?_
  simp only [step, Links.answerWith, hx, ha, hr, hp, hk, if_pos c, exec_bind, op_hash]
  rw [exec_mapM (v := fun _ _ => 0) fun g => exec_each fun j => by split; exacts [op_use up .., rfl]]
  erw [op_signal, exec_each (v := fun _ => 0) fun j => by split; exacts [op_tag .., rfl]]
  rfl
theorem sign_goes {i r} {rq : Request p} {pub : List (Pub p)} {l msg} (hk : (s.holderKey X.E X.sl i r).isSome) (up : Up B r (.inr i))
    (hc : s.nonces.length < X.cap) (hR : rq.Rules) (hi : i ∈ rq.signers) (hn : rq.nonces = 0) (hg : rq.groups = [0])
    (hp : ∃ P, pub = [P] ∧ (P l).1 = false) (ht : ∀ y ∈ s.takes, y.rq = rq ∧ y.pub = pub) (hm : s.msg1 (i, r, 0, 0, l) = none) :
    ∃ ns y ch, Goes X (s, B) ({ s with
      nonces := ns, takes := s.takes ++ [y], msg1 := update s.msg1 (i, r, 0, 0, l) (some msg), chain := ch }, B) ∧
      ns.length = s.nonces.length + 1 ∧ y.i = i ∧ y.run = r ∧ y.lab = 0 ∧ y.rq = rq ∧ y.pub = pub := by
  have a : Goes X (s, B) ({ s with nonces := s.nonces ++ [(i, r, 0, true)] }, B) := .one (.nonce i r) (by
    simp only [step, Links.answerWith, if_pos (And.intro hk hc)]; erw [exec_bind, op_nonce]; rfl)
  obtain ⟨⟨kid, k⟩, hk⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 (List.mem_append_right s.nonces
    (List.mem_singleton_self ((i, r, rq.nonces i, true) : Fin p.N × Run p × Digest × Bool))))
  let y : Take p L := ⟨i, r, 0, rq, pub, fun g => (rq.groups.map fun _ _ => 0).getD (rq.groups.idxOf g) 0⟩
  have b : Goes X ({ s with nonces := s.nonces ++ [(i, r, 0, true)] }, B) ({ s with
      nonces := (s.nonces ++ [(i, r, 0, true)]).set m (i, r, 0, false), takes := s.takes ++ [y] }, B) := .one (.accept i r 0 rq pub 0) (by
    simp only [hn, Pi.zero_apply] at hm'
    simp only [step, Links.answerWith, show State.holderKey X.E X.sl { s with nonces := s.nonces ++ [(i, r, 0, true)] } i r = _ from hk,
      hn, Pi.zero_apply, hm', if_pos (And.intro hR hi), exec_bind, op_hash]
    erw [op_test up]
    simp only [if_true, exec_bind]
    rw [exec_mapM (v := fun _ _ => 0) fun g => exec_each fun j => by split; exacts [op_use up .., rfl]]
    rfl)
  obtain ⟨P, rfl, hP⟩ := hp
  obtain ⟨y', hy'⟩ : ∃ y', (s.takes ++ [y]).find? (fun y => y.i = i ∧ y.run = r ∧ y.lab = 0) = some y' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, by simp, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
  have e : y'.rq = rq ∧ y'.pub = [P] := (List.mem_append.1 (List.mem_of_find?_eq_some hy')).elim (ht y') fun q =>
    List.mem_singleton.1 q ▸ ⟨rfl, rfl⟩
  have q : y'.run = r := (of_decide_eq_true (List.find?_some (p := fun y : Take p L => decide (y.i = i ∧ y.run = r ∧ y.lab = 0)) hy')).2.1
  refine ⟨(s.nonces ++ [(i, r, 0, true)]).set m (i, r, 0, false), y, update s.chain (i, r, 0, 0, l) 0,
    a.trans (b.trans (.one (.round1 (i, r, 0, 0, l) msg) ?_)), by simp, rfl, rfl, rfl, rfl, rfl⟩
  have tk : State.took { s with nonces := (s.nonces ++ [(i, r, 0, true)]).set m (i, r, 0, false), takes := s.takes ++ [y] }
      (i, r, 0, 0, l) = some (y', (P l).2) := by
    unfold State.took; erw [hy']; simp [e.1, e.2, hg, hP]
  simp only [step, Links.answerWith, tk, hm, if_true, exec_bind, op_hash]
  erw [op_signal, pad, exec_map, exec_each (v := fun _ => 0) fun j => by
    split
    · split
      · exact op_use (q ▸ up) ..
      · rw [exec_map, op_use (q ▸ up)]; exact Prod.ext neg_zero rfl
    · rfl]
  rfl
/-- Steps for the members of a finite set, one after another. -/
theorem goes_all {ι : Type} [DecidableEq ι] (T : Finset ι) (J : Finset ι → Both p L κ → Prop) (h0 : J ∅ u)
    (h : ∀ D a v, D ⊆ T → a ∈ T → a ∉ D → J D v → ∃ v', Goes X v v' ∧ J (insert a D) v') : ∃ v, Goes X u v ∧ J T v := by
  have (D : Finset ι) (hD : D ⊆ T) : ∃ v, Goes X u v ∧ J D v := by
    induction D using Finset.induction_on with
    | empty => exact ⟨u, .refl _, h0⟩
    | insert a D ha ih =>
      obtain ⟨v, g, j⟩ := ih ((subset_insert ..).trans hD)
      obtain ⟨v', g', j'⟩ := h D a v ((subset_insert ..).trans hD) (hD (mem_insert_self ..)) ha j
      exact ⟨v', g.trans g', j'⟩
  exact this T Subset.rfl
end After

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (cap : Cap p)
/-- **Witness: the game on real links can be won.** With no corrupt party and one name of a run, an adversary within some counts
links all parties, runs an honest key generation and wins with a positive chance, for every KEM, hash and ExpandA. -/
theorem winnable (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (h1 : p.runs = 1) (hM : p.M + p.N ≤ cap.n) (hS : 0 < cap.runs)
    (hd : sl.d ≤ 32) {count : ℕ} (hc : 1 ≤ count) (n : ℕ) : ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧
      0 < Kem.chance (net p L).host false (Net.onKem cap.runs (game cap.n H E sl count n 𝒜)) := by
  let k : KeyDraw := (0, 0, fun _ => 0)
  let r : Run p := ⟨0, by omega⟩
  have hM' : p.M + p.N ≤ p.procs := hM.trans ((Nat.le_add_right ..).trans cap.room)
  obtain ⟨τ, hτ⟩ := Engine.Witness.keys_made (O := zeroFix p L) (H := H) (E := E) hp hC hM' hd (fun _ => rfl) k
  obtain ⟨st, hst⟩ := Engine.Witness.exists_keyTable (L := L) hp τ
  obtain ⟨I, hl, hs, hk, -⟩ := hτ _ r (hst (fun _ _ k => if k = 1 then st else 0) r fun _ => rfl)
  obtain ⟨z, hz⟩ := (Kem.seeds κ ((net p L).host (S := cap.runs))).support_nonempty
  let X : Stage p L κ cap.runs := ⟨z, Engine.Witness.tableOf fun _ _ k => if k = 1 then st else 0, r, .inr (), cap.n, H, E, sl, hp, hC, hS⟩
  have hI : Reached X.H X.E X.sl X.ω I := hl.reached
  have b : I.batches = [] := by rw [hs]; rfl
  obtain ⟨u, ⟨l, go⟩, h⟩ := lift_leads (X := X) (fun _ => rfl) hl ⟨by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl,
    ⟨(keys_le h1 hI).1.trans hM, by simp [b]⟩, (keys_le h1 hI).2, by simp [b]⟩
  have e := OneKey.helperKey_eq_keyOf hp ((Engine.reaches p L sl H E _ hp).2 I hl.reached) (hk ⟨0, by have := hp.1.2.2.1; omega⟩)
  obtain ⟨σ, hσ⟩ := GyreHelped.Witness.exists_accepted H (k.2.2, E k.2.2) (Engine.Witness.draw_short k)
  refine ⟨_, _, _, _, _, _, _, script_counted H E sl cap (r, [], σ) l, chance_pos (flat z _ r (.inr ())) cap.n H E sl hz (r, [], σ) l _
    (P := Wins H E count n (r, [], σ) u.1) (by rw [go]; simp only [accepts_fixed, pure_bind]; rfl) ?_⟩
  have born : u.1.born = [r] := h.born.trans (by rw [hs])
  refine ⟨?_, by simp [born], by simp [State.Signed, h.rest.2.2.1], by simpa [born] using hc, by simp [State.lanes, h.rest.2.2.1]⟩
  rw [h.keyOf hI, ← e, Accepted]
  erw [hσ]
  simp [Env.Pr, Env.law_pure]
/-- **Witness: an honest run reaches a take and round 1.** With no corrupt party and one name of a run, for each request on group
0 that meets the rules, lane and message, an adversary within some counts ends with a positive chance in a state where the run
counts, each sender has handed off the group, each signer has taken the label, the lane is taken and the message is signed. -/
theorem takes (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (h1 : p.runs = 1) (hM : p.M + p.N ≤ cap.n) (hS : 0 < cap.runs) (hd : sl.d ≤ 32)
    (hG : 1 ≤ p.groups) {rq : Request p} (hR : rq.Rules) (hg : rq.groups = [0]) (hn : rq.nonces = 0) (l : Fin p.κ) (msg : Bytes) :
    ∃ (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), Counted cap H E sl 𝒜 Q Nn Qc QG Qb Rk ∧
      0 < reaches cap.n H E sl cap.runs 𝒜 fun _ s => ∃ r ∈ s.born, (∀ b ∈ rq.senders, (b.val, 0) ∈ s.spent) ∧
        (∀ i ∈ rq.signers, ∃ y ∈ s.takes, y.i = i ∧ y.run = r ∧ y.rq = rq) ∧ (∃ lab, (lab, 0, l) ∈ s.lanes r) ∧ s.Signed r msg := by
  let r : Run p := ⟨0, by omega⟩
  let t : TaskNo p := ⟨1, by omega⟩
  have hM' : p.M + p.N ≤ p.procs := hM.trans ((Nat.le_add_right ..).trans cap.room)
  obtain ⟨ω, outs, -, ho, hb⟩ := batch_made_len (H := H) (E := E) (sl := sl) hp hC hM' hd r t rfl (0, 0, fun _ => 0) (0, 0, 0, 0)
  obtain ⟨I, hl, hs, len⟩ := hb (zeroFix p L) fun _ => rfl
  obtain ⟨z, hz⟩ := (Kem.seeds κ ((net p L).host (S := cap.runs))).support_nonempty
  let rid := firstRid (le_of_add_le_left hM') r t
  let X : Stage p L κ cap.runs := ⟨z, ω, r, .inl (t, rid.nonces), cap.n, H, E, sl, hp, hC, hS⟩
  have hI : Reached X.H X.E X.sl X.ω I := hl.reached
  obtain ⟨⟨s, B⟩, g₀, h⟩ := lift_leads (X := X) (fun _ => rfl) hl ⟨by rw [hs.rest]; rfl, by rw [hs.rest]; rfl, by rw [hs.rest]; rfl,
    ⟨(keys_le h1 hI).1.trans hM, by rw [len]; exact le_of_add_le_left hM⟩, (keys_le h1 hI).2, fun w hw => by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨R, e, -⟩ := hs.passed ⟨n, len ▸ hn⟩
      rw [show I.batches[n] = _ from (List.getElem?_eq_some_iff.1 e).2]
      exact ⟨rfl, fun ns e => by cases e; rfl⟩⟩
  obtain ⟨⟨s₁, B₁⟩, g₁, rfl, e₁, -, a₁⟩ := goes_all (X := X) (u := (s, B)) rq.senders (fun D v => v.2 = B ∧ v.1 = { s with spent := v.1.spent } ∧
      (∀ e ∈ v.1.spent, ∃ b ∈ D, e.1 = b.val) ∧ ∀ b ∈ D, (b.val, 0) ∈ v.1.spent)
    ⟨rfl, rfl, by simp [show s.spent = [] from h.rest.1], by simp⟩ fun D b ⟨s', _⟩ _ hb hD ⟨e, e', a, a'⟩ => by
      dsimp only at e e' a a'; subst e
      obtain ⟨R, e₀, ps⟩ := hs.passed b
      obtain ⟨x, hx, ⟨⟨dn, tn, e, l1, l2⟩, ht⟩, up, -, hrid⟩ := h.batches.2 _ _ e₀
      obtain ⟨_, key, blind, ν, v, kid, dg, made⟩ := x
      dsimp only at e hrid; subst e
      obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 (mt hrid.1 (by simp [Engine.Witness.withRec, Engine.Witness.signBase]))
      obtain ⟨⟨kid', hk⟩, -⟩ := h.helperKey hI (hs.helper b)
      refine ⟨_, handoff_goes (s := s') (rq := rq) (n := b.val) (a := b) (by rw [e']; exact hx) rfl rfl
        ((sign_plan hC E ht l1 l2 rfl rfl ((Reached.core hI).batch _ _ e₀).counted).trans ps) (by rw [e']; exact hk) up
        ⟨hR, hb, fun g q => by
          obtain rfl : g = 0 := by simpa [hg] using q
          exact ⟨Nat.one_pos, fun q => by obtain ⟨c, hc, e⟩ := a _ q; exact hD (Fin.ext e ▸ hc)⟩⟩, rfl, by rw [e'], fun y q => ?_, fun c q => ?_⟩
      · rcases List.mem_append.1 q with q | q
        · exact (a y q).imp fun _ k => ⟨mem_insert_of_mem k.1, k.2⟩
        · exact ⟨b, mem_insert_self .., by simp only [hg, List.map_cons, List.map_nil, List.mem_singleton] at q; rw [q]⟩
      · rcases mem_insert.1 q with rfl | q
        · simp [hg]
        · exact List.mem_append_left _ (a' c q)
  dsimp only at e₁ a₁
  let P : Pub p := fun l => ((outs ⟨0, Nat.one_pos⟩).void l, Bare.lowD fun c => (outs ⟨0, Nat.one_pos⟩).d c l)
  obtain ⟨⟨s₂, B₂⟩, g₂, rfl, e₂, -, t₂, -, a₂⟩ := goes_all (X := X) (u := (s₁, B₁)) rq.signers (fun D v => v.2 = B₁ ∧
      v.1 = { s₁ with nonces := v.1.nonces, takes := v.1.takes, msg1 := v.1.msg1, chain := v.1.chain } ∧ v.1.nonces.length = #D ∧
      (∀ y ∈ v.1.takes, y.rq = rq ∧ y.pub = [P]) ∧ (∀ i ∉ D, v.1.msg1 (i, r, 0, 0, l) = none) ∧
      ∀ i ∈ D, v.1.msg1 (i, r, 0, 0, l) = some msg ∧ ∃ y ∈ v.1.takes, y.i = i ∧ y.run = r ∧ y.lab = 0)
    ⟨rfl, rfl, by rw [e₁]; simp [show s.nonces = [] from h.rest.2.1], by rw [e₁]; simp [show s.takes = [] from h.rest.2.2.1],
      fun _ _ => by rw [e₁]; exact congrFun h.rest.2.2.2 _, by simp⟩ fun D i ⟨s', _⟩ _ hi hD ⟨e, e', a, b, c, d⟩ => by
      dsimp only at e e' a b c d; subst e
      obtain ⟨hk, up⟩ := h.holderKey hI (i := i) (r := r) (Option.isSome_iff_exists.2 ⟨_, hs.holder i⟩)
      have lt : #D < p.N := by simpa using card_lt_card (ssubset_univ_iff.2 fun e : D = univ => hD (e ▸ mem_univ i))
      obtain ⟨ns, y, ch, go, k⟩ := sign_goes (X := X) (s := s') (msg := msg) (by rw [e', e₁]; exact hk) up (by show _ < cap.n; omega) hR hi hn hg
        ⟨P, rfl, (ho _ l).1⟩ b (c i hD)
      refine ⟨_, go, rfl, by rw [e'], by simp [k.1, a, hD], fun y' q => (List.mem_append.1 q).elim (b y') fun q =>
        List.mem_singleton.1 q ▸ k.2.2.2.2, fun j q => ?_, fun j q => ?_⟩
      · rw [mem_insert, not_or] at q
        exact (update_of_ne (by simpa using q.1) ..).trans (c j q.2)
      · rcases eq_or_ne j i with rfl | ne
        · exact ⟨update_self .., y, by simp, k.2.1, k.2.2.1, k.2.2.2.1⟩
        · obtain ⟨d1, y', d2, d3⟩ := d j ((mem_insert.1 q).resolve_left ne)
          exact ⟨(update_of_ne (by simpa using ne) ..).trans d1, y', List.mem_append_left _ d2, d3⟩
  dsimp only at e₂ t₂ a₂
  obtain ⟨ms, go⟩ := g₀.trans (g₁.trans g₂)
  obtain ⟨i, hi⟩ : rq.signers.Nonempty := by rw [← card_pos, hR.2.2.1]; exact hp.2.1
  obtain ⟨-, y, hy, y1, y2, y3⟩ := a₂ i hi
  refine ⟨_, _, _, _, _, _, _, script_counted H E sl cap (r, [], (GyreHelped.Witness.exists_accepted H ((0 : KeyDraw).2.2, E (0 : KeyDraw).2.2)
    (Engine.Witness.draw_short 0)).choose) ms, reaches_pos (flat z ω r X.d) cap.n H E sl hz _ ms ?_⟩
  rw [go]
  refine ⟨r, by rw [e₂, e₁]; exact h.born ▸ (by rw [hs.rest]; exact List.mem_cons_self), by rw [e₂]; exact a₁,
    fun j hj => (a₂ j hj).2.imp fun y k => ⟨k.1, k.2.1, k.2.2.1, (t₂ y k.1).1⟩, ⟨0, ?_⟩,
    y, hy, y2, 0, l, fun j hj => y3 ▸ (a₂ j ((t₂ y hy).1 ▸ (mem_sdiff.1 hj).1)).1⟩
  obtain ⟨y', hy'⟩ : ∃ y', s₂.takes.find? (fun y' => y'.i = y.i ∧ y'.run = r ∧ y'.lab = y.lab) = some y' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, hy, by simp [y2]⟩)
  have e := t₂ y' (List.mem_of_find?_eq_some hy')
  refine mem_biUnion.2 ⟨y, by simp [hy, y2], mem_image.2 ⟨(0, l), mem_filter.2 ⟨by simp [(t₂ y hy).1, hg], ?_⟩, by rw [y3]⟩⟩
  unfold State.took; erw [hy']; simp [e.1, e.2, hg, P, (ho _ l).1]

/-! ## Two setups -/

/-- Setting A at 3 of 5: the five holders are their own helpers, with one lane, and no party is corrupt. -/
def setupA : Setup := { Engine.Witness.setupA with procs := 16 + 2 ^ 512 }
/-- Setting B at 2 of 3 holders, with five helpers apart, at most one corrupt, and two lanes; no party is corrupt. -/
def setupB : Setup := { Engine.Witness.setupB with procs := 16 + 2 ^ 512 }
/-- Caps of 16 processes and one key generation. -/
def capA : Cap setupA := ⟨16, 1, le_rfl⟩
def capB : Cap setupB := ⟨16, 1, le_rfl⟩
/-- **Witness: the premises can be met**, in both settings, with a cap. -/
theorem setups_ok : setupA.Ok ∧ setupB.Ok :=
  have procs (p : Setup) (n : ℕ) (h : p.Ok) : Setup.Ok { p with procs := n } := h
  ⟨procs _ _ Engine.Witness.setupA_ok, procs _ _ Engine.Witness.setupB_ok⟩
/-- At 3 of 5, holders 0, 1 and 2 sign and all five helpers send, so each signer is also a sender. -/
def requestA : Request setupA := ⟨[0], ({0, 1, 2} : Finset (Fin 5)), 0, 1, univ⟩
/-- With helpers apart, holders 0 and 1 sign at the level of two lanes, and all five helpers send. -/
def requestB : Request setupB := ⟨[0], ({0, 1} : Finset (Fin 3)), 0, 2, univ⟩
variable (κ)
/-- **The game on real links can be won at 3 of 5**, with the design's lock field. -/
theorem winnable_A (n : ℕ) : ∃ (𝒜 : Adversary setupA GyreHelped.Witness.designLock κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted capA H E Key.designSlots 𝒜 Q Nn Qc QG Qb Rk ∧
      0 < Kem.chance (net setupA _).host false (Net.onKem 1 (game 16 H E Key.designSlots 1 n 𝒜)) :=
  winnable H E Key.designSlots capA setups_ok.1 ⟨rfl, rfl⟩ rfl (by decide) Nat.one_pos (by decide) le_rfl n
/-- **The game on real links can be won with helpers apart**, with the design's lock field. -/
theorem winnable_B (n : ℕ) : ∃ (𝒜 : Adversary setupB GyreHelped.Witness.designLock κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted capB H E Key.designSlots 𝒜 Q Nn Qc QG Qb Rk ∧
      0 < Kem.chance (net setupB _).host false (Net.onKem 1 (game 16 H E Key.designSlots 1 n 𝒜)) :=
  winnable H E Key.designSlots capB setups_ok.2 ⟨rfl, rfl⟩ rfl (by decide) Nat.one_pos (by decide) le_rfl n
/-- **An honest run at 3 of 5 reaches the takes and round 1**, where each signer is also a sender. -/
theorem takes_A (msg : Bytes) : ∃ (𝒜 : Adversary setupA GyreHelped.Witness.designLock κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted capA H E Key.designSlots 𝒜 Q Nn Qc QG Qb Rk ∧ 0 < reaches 16 H E Key.designSlots 1 𝒜 fun _ s => ∃ r ∈ s.born,
      (∀ b ∈ requestA.senders, (b.val, 0) ∈ s.spent) ∧ (∀ i ∈ requestA.signers, ∃ y ∈ s.takes, y.i = i ∧ y.run = r ∧ y.rq = requestA) ∧
        (∃ lab, (lab, 0, (0 : Fin 1)) ∈ s.lanes r) ∧ s.Signed r msg :=
  takes H E Key.designSlots capA setups_ok.1 ⟨rfl, rfl⟩ rfl (by decide) Nat.one_pos (by decide) le_rfl
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl rfl _ msg
/-- **An honest run with helpers apart reaches the takes and round 1**, on either lane. -/
theorem takes_B (l : Fin 2) (msg : Bytes) : ∃ (𝒜 : Adversary setupB GyreHelped.Witness.designLock κ) (Q Nn Qc QG Qb Rk : ℕ),
    Counted capB H E Key.designSlots 𝒜 Q Nn Qc QG Qb Rk ∧ 0 < reaches 16 H E Key.designSlots 1 𝒜 fun _ s => ∃ r ∈ s.born,
      (∀ b ∈ requestB.senders, (b.val, 0) ∈ s.spent) ∧ (∀ i ∈ requestB.signers, ∃ y ∈ s.takes, y.i = i ∧ y.run = r ∧ y.rq = requestB) ∧
        (∃ lab, (lab, 0, l) ∈ s.lanes r) ∧ s.Signed r msg :=
  takes H E Key.designSlots capB setups_ok.2 ⟨rfl, rfl⟩ rfl (by decide) Nat.one_pos (by decide) le_rfl
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ rfl rfl l msg
end GyreHelped.Links.Witness
