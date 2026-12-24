import MoulinHelped.Adaptive.Proof.MoreNeat
import MoulinHelped.Adaptive.Proof.MoreBoxed
/-! # What holds on either side is kept by falls and by the moves of other kinds -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

theorem lane_start : Lane g Sx Sp ω D (.init : Stand G) { coins := [], moved := [] } (fun _ => none) [] ∧
    Said g D (.init : Stand G) { coins := [], moved := [] } [] := by
  have none (k p d) : ¬ At (.init : Stand G) { coins := [], moved := [] } k p d := fun ⟨_, h, _⟩ => nomatch h
  refine ⟨⟨Stand.tidy_init, empty_subset _, neat_start, ⟨rfl, fun _ _ h => nomatch h⟩, boxed_start, rfl, fun _ => rfl, fun k i p => ?_, nofun,
    fun _ h => (nomatch h), fun d k p h => (none k p d h).elim⟩, fun _ _ _ => rfl, fun _ _ => ?_, fun _ h => nomatch h⟩
  · simp only [none, false_and, exists_false, if_false]; rfl
  · funext k; simp [cut]
theorem Lane.coins (h : Lane g Sx Sp ω D z n who l) : n.coins = (List.range z.w.tables.length).map (now ω n) := by
  refine List.ext_getElem (by simp [h.drawn.length]) fun k lt _ => ?_
  simp only [List.getElem_map, List.getElem_range, now, List.getElem?_eq_getElem lt, Option.getD_some]
theorem Roster.session (ro : Roster w) (hC : C ∈ crowds w) : ∃ I ∈ w.committed[C.no]?, C.t = I.1.1.afterCommit := by
  obtain ⟨no, e⟩ := List.getElem?_of_mem hC
  obtain ⟨rfl, -, -, h, -⟩ := ro.one no C e
  exact h
theorem Drawn.next (h : Drawn ω D z n who) (neat : Neat g z) (x : Act G) (e : z₁.links = z.links) : who.next z x z₁ = who := by
  funext d
  unfold Who.next
  rw [e]
  split_ifs with m
  · rfl
  · rcases hw : who d with _ | i
    · rfl
    · obtain ⟨C, hC, st⟩ := h.first d i hw
      exact absurd (st.round neat hC).2.2.1 m
section
variable (neat : Neat g z) (ro₁ : Roster z₁.w) (up : Onward z z₁) (len : n.moved.length = z.w.committed.length) (drift : Drift g Sx z.w n n₁)
include up drift in
theorem At.on {k p} (ro : Roster z.w) (h : At z n k p d) : At z₁ n₁ k p d := by
  obtain ⟨C, hC, r, e, y, hy, rfl⟩ := h
  obtain ⟨I, hI, -⟩ := ro.session hC
  obtain ⟨y₁, h₁, ek, -⟩ := drift _ I hI y hy
  exact ⟨C, up.crowds.subset hC, r, e, y₁, h₁, ek⟩
include neat ro₁ up len drift in
theorem At.back {k p} (h : At z₁ n₁ k p d) (hC : C ∈ crowds z.w) (st : Stepped z.s C i d) : At z n k p d := by
  obtain ⟨C₁, hC₁, r, e, y₁, h₁, rfl⟩ := h
  obtain rfl := ro₁.apart C (up.crowds.subset hC) C₁ hC₁ d (st.round neat hC).1.under r.under
  obtain ⟨I, hI, -⟩ := neat.roster.session hC
  have hy := List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 hI).1 : C₁.no < n.moved.length)
  obtain ⟨y₂, h₂, ek, -⟩ := drift _ I hI _ hy
  cases h₁.symm.trans h₂
  exact ⟨C₁, hC, r, e, _, hy, ek.symm⟩
include neat ro₁ up len drift in
theorem Drawn.on (h : Drawn ω D z n who) (count : n₁.coins.length = z₁.w.tables.length) (same : now ω n₁ = now ω n) (links : z₁.links = z.links)
    (marks : z₁.s.fast.marks = z.s.fast.marks) (sent : n₁.sent = n.sent) : Drawn ω D z₁ n₁ who := by
  have mk (i d) : z₁.s.Marked i d ↔ z.s.Marked i d := by unfold State.Marked; rw [marks]
  have by_who {k p d i} (e : who d = some i) : At z₁ n₁ k p d ↔ At z n k p d :=
    let ⟨_, hC, st⟩ := h.first d i e; ⟨fun a => a.back neat ro₁ up len drift hC st, At.on up drift neat.roster⟩
  have by_mark {k p d i} (e : z.s.Marked i d) : At z₁ n₁ k p d ↔ At z n k p d :=
    let ⟨_, hC, st⟩ := neat.marks i d e; ⟨fun a => a.back neat ro₁ up len drift hC st, At.on up drift neat.roster⟩
  refine ⟨count, fun k => same ▸ h.shorn k, fun k i p => ?_, fun d i e => ?_, fun y hy => ?_, fun d k p a i hi m c => ?_⟩
  · have e₁ : (∃ d, At z₁ n₁ k p d ∧ who d = some i) ↔ ∃ d, At z n k p d ∧ who d = some i :=
      exists_congr fun d => and_congr_left by_who
    have e₂ : (∃ d, At z₁ n₁ k p d ∧ z₁.s.Marked i d) ↔ ∃ d, At z n k p d ∧ z.s.Marked i d :=
      exists_congr fun d => by rw [mk]; exact and_congr_left by_mark
    simp only [same, e₁, e₂]
    exact h.round k i p
  · obtain ⟨C, hC, st⟩ := h.first d i e
    exact ⟨C, up.crowds.subset hC, st.on up⟩
  · obtain ⟨i, e, r⟩ := h.links y (links ▸ hy)
    exact ⟨i, e, fun k p a => r k p ((by_who e).1 a)⟩
  · rw [mk] at m
    rw [sent]
    exact h.sent d k p ((by_mark m).1 a) i hi m fun c' => c (by unfold Closer at c' ⊢; rw [mk, marks]; exact c')
end
theorem shut_back (fit : G.Fit) (bears : G.Bears D) (neat : Neat g z) (ro₁ : Roster z₁.w) (marks : z₁.s.fast.marks = z.s.fast.marks) (h : Shut D z₁ d) :
    Shut D z d := by
  let _ := Bad.of (∅ : Finset (Party G))
  have mk (i) : z₁.s.Marked i d ↔ z.s.Marked i d := by unfold State.Marked; rw [marks]
  obtain ⟨⟨C₁, hC₁, r⟩, all⟩ := h
  obtain ⟨i, hi⟩ := signers_left fit bears ro₁ hC₁ r.short.1.1
  obtain ⟨C, hC, st⟩ := neat.marks i d ((mk i).1 (all i (r.under.t ▸ hi)))
  exact ⟨⟨C, hC, (st.round neat hC).1⟩, fun i hi => (mk i).1 (all i hi)⟩
theorem mask_notes (e : n₁.masks = n.masks) (e' : n₁.sums = n.sums) (d : Transcript G) (σ : OutputShares) (x : Step) : n₁.mask d σ x = n.mask d σ x := by
  unfold Notes.mask; rw [e, e']
/-- Moves at attempts of six rounds leave the sum of a closed round alone. -/
theorem whole_on {y₁ : Moved G} {I} (neat : Neat g z) (ch : Chain Sx Sp z.w (Shut D z)) (hC : C ∈ crowds z.w) (shut : Shut D z d) (under : C.Under d)
    (hI : z.w.committed[C.no]? = some I) (et : C.t = I.1.1.afterCommit) (hy : n.moved[C.no]? = some y) (hy₁ : n₁.moved[C.no]? = some y₁)
    (drift : Drift g Sx z.w n n₁) (hb : ∀ k < 32, base C l₁ k = base C l k) (masks : n₁.masks = n.masks) (sums : n₁.sums = n.sums)
    (push : Pushed D z n z₁ n₁) : whole g D z₁.s n₁ l₁ C y₁ d = whole g D z.s n l C y d := by
  let _ := Bad.of (∅ : Finset (Party G))
  obtain ⟨y₂, h₂, -, sec, hid⟩ := drift _ I hI y hy
  cases hy₁.symm.trans h₂
  obtain ⟨C', hC', r⟩ := shut.1
  obtain rfl := neat.roster.apart C hC C' hC' d under r.under
  have off (k) (hk : k ∈ C'.ts d) : ¬ Sx C'.no k := (ch.off d shut C' hC under k hk).1
  have hid' : Hidden (mat g C'.t) (rank C' d) (y₁.total - y.total) := by
    rw [et, mat_after]
    refine hid.mono fun k => ?_
    have := r.most
    unfold rank
    by_cases a : k ∈ C'.ts d
    · simp only [if_pos a, if_neg (off k a)]; omega
    · rw [if_neg a]; exact Nat.zero_le _
  have es : y₁.secret = y.secret + (y₁.total - y.total) := by rw [← sec, add_sub_cancel]
  have eg : gains g C' d l₁ y₁.secret = gains g C' d l y.secret := gains_congr r hb fun k hk => by
    rw [es, Pi.add_apply, (hid.nonce k).2.2 (by rw [if_neg (off k hk)]), add_zero]
  unfold whole
  dsimp only
  obtain ⟨i₀, -⟩ : C'.t.parties.Nonempty := by
    obtain ⟨no, e⟩ := List.getElem?_of_mem hC
    exact (neat.roster.one no _ e).2.1.2.1
  rw [eg, mask_notes masks sums]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
  · obtain ⟨C₂, hC₂, st⟩ := neat.marks i d (shut.2 i hi)
    obtain rfl := neat.roster.apart C' hC C₂ hC₂ d under (st.round neat hC₂).1.under
    obtain ⟨b, hb', e₁, e₂, sh, -⟩ := st
    rw [push _ i ⟨b, hb', e₁, e₂, C₂, e₂ ▸ neat.roster.mem hC, sh.1⟩ I hI y hy y₁ hy₁, add_right_comm, under.t]
    exact (sum_blind r (hid'.smul _) i _ n).1
  · rw [es, add_right_comm]
    exact (sum_blind r hid' i₀ _ n).2.2
/-- Another move. The program may have run on another state of the ideal signer than the one that go names. -/
theorem old_lane {x : Move G} {r : x.Reply} (fit : G.Fit) (bears : G.Bears D') (sub : D ⊆ D') (h : Lane g Sx Sp ω D z n who l)
    (go : Goes (box G g) (moveAt ω D x z n) l τ ((r, z₁), n₁) l₁) (scope : Scope Sx Sp D' z₁) (framed : Framed ω z n z₁ n₁)
    (count : n₁.coins.length = z₁.w.tables.length) (drift : Drift g Sx z.w n n₁)
    (recs : n₁.moved.length = z₁.w.committed.length ∧ ∀ (no : ℕ) y, n₁.moved[no]? = some y → y.k < n₁.coins.length ∧
      ∀ (no' : ℕ) y', n₁.moved[no']? = some y' → y'.k = y.k → no' = no)
    (calls : ∀ c ∈ τ, Touch (onBlocks Sx) c.1 ∧ New (8 * z.w.committed.length) c.1) :
    Lane g Sx Sp ω D z₁ n₁ who l₁ ∧ now ω n₁ = now ω n ∧ who.next z (.move x) z₁ = who ∧ (∀ C ∈ crowds z.w, ∀ k < 32, base C l₁ k = base C l k) ∧
      (Pushed D z n z₁ n₁ → Said g D z n l → Said g D z₁ n₁ l₁) := by
  have st := go.steps
  obtain ⟨neat₁, up⟩ := move_neat fit h.tidy h.neat go
  have ch := chain_shut fit bears sub h.neat (scope.back up)
  have marks : z₁.s.fast.marks = z.s.fast.marks := by rw [framed.fast]
  have shut (d) : Shut D z₁ d ↔ Shut D z d := ⟨shut_back fit (bears.mono sub) h.neat neat₁.roster marks, fun e => e.on up⟩
  obtain ⟨masks, sent, sums, extra⟩ := framed.notes
  obtain ⟨boxed, hb⟩ := h.boxed.frame h.neat.roster neat₁.roster ch h.recs.1 scope.sub up.crowds drift ⟨masks, sums, extra⟩ go calls
  have same : now ω n₁ = now ω n := by
    funext k
    rcases framed.coins with e | e <;> unfold now <;> rw [e]
    rcases lt_trichotomy k n.coins.length with q | rfl | q
    · rw [List.getElem?_append_left q]
    · simp
    · rw [List.getElem?_eq_none q.le, List.getElem?_eq_none (by simp; omega)]
  refine ⟨⟨h.tidy.step st, (congrArg List.toFinset st.1).subset.trans h.sub, neat₁, recs, boxed.notes rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) shut,
    h.drawn.on h.neat neat₁.roster up h.recs.1 drift count same framed.links marks sent⟩, same, h.drawn.next h.neat _ framed.links, hb,
    fun push said => ⟨fun d i m => ?_, sent ▸ said.short, fun C hC y₁ hy₁ d cl under => ?_⟩⟩
  · rw [sent]; exact said.zero d i fun m' => m (by unfold State.Marked at m' ⊢; rwa [marks])
  · rw [shut] at cl
    obtain ⟨C', hC', r⟩ := cl.1
    obtain rfl := neat₁.roster.apart C' (up.crowds.subset hC') C hC d r.under under
    obtain ⟨I, hI, et⟩ := h.neat.roster.session hC'
    have hy := List.getElem?_eq_getElem (h.recs.1 ▸ (List.getElem?_eq_some_iff.1 hI).1 : C.no < n.moved.length)
    rw [sent, said.total C hC' _ hy d cl under, whole_on h.neat ch hC' cl under hI et hy hy₁ drift (hb C hC') masks sums push]
theorem fall_lane (h : Lane g Sx Sp ω D z n who l) (hi : i ∈ D) (may : z.May i) : Lane g Sx Sp ω D (z.without i) n who l ∧
    who.next z (.fall i) (z.without i) = who ∧ (∀ no k, (z.without i).s.sharesOf no k = z.s.sharesOf no k) ∧ (Said g D z n l → Said g D (z.without i) n l) := by
  obtain ⟨neat₁, up⟩ := fall_neat h.tidy h.neat i
  have shut (d) : Shut D (z.without i) d ↔ Shut D z d := by unfold Shut; rw [crowds_without]; rfl
  have shares (no k) : (z.without i).s.sharesOf no k = z.s.sharesOf no k := by
    have e (b : OnlineRun G) : let b' : OnlineRun G := if b.party = i then { b with wait := none, result := none } else b
        b'.party = b.party ∧ b'.own = b.own := by dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
    simp only [State.sharesOf, Stand.without, List.find?_map, Function.comp_def, (e _).1, (e _).2]
    cases z.s.runs.find? _ with
    | none => rfl
    | some b => exact congrArg Prod.snd (e b).2
  have drift : Drift g (fun _ _ => False) z.w n n := fun _ _ _ y hy => ⟨y, hy, rfl, by rw [sub_self, sub_self], by rw [sub_self]; exact .zero⟩
  refine ⟨⟨h.tidy.without may, by rw [Stand.fallen_without]; exact insert_subset hi h.sub, neat₁, h.recs,
    h.boxed.notes crowds_without ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) shut, h.drawn.on h.neat neat₁.roster up h.recs.1 drift h.drawn.length rfl rfl rfl rfl⟩,
    h.drawn.next h.neat _ rfl, shares, fun said => ⟨said.zero, said.short, fun C hC y hy d cl under => ?_⟩⟩
  rw [said.total C (crowds_without ▸ hC) y hy d ((shut d).1 cl) under]
  simp only [whole, shares]
end MoulinHelped.Adaptive.More
