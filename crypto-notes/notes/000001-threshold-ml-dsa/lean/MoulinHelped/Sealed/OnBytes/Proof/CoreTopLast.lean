import MoulinHelped.Sealed.OnBytes.Proof.CoreTopStart
import MoulinHelped.Sealed.OnBytes.Proof.CoreTied
import MoulinHelped.Threshold.Proof.Keep
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinHelped.Approvals (pubs)
open MoulinHelped.Threshold
open scoped ENNReal
variable {w : Both D} {m : ℕ}

/-! ## The last step -/
theorem honest_log {L : Log (layered D)} {h c} : (model D).Honest L h c ↔ ¬ L.Corrupt c :=
  ⟨fun u v => u.2 ⟨c, rfl, v, fun x => x.1⟩, fun u => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => u (e ▸ v)⟩⟩
theorem fresh_message' (hG : G.Ok) (J : w.Static m) {f : Forgery (types G V)} (born : w.B.log.Born f.origin)
    (new : (model D).New w.B.log w.B.log.Approved false 4 f) : ∃ x ∈ w.z.2.stored[(pubs w.z).findIdx fun x => decide (x.2 ∈ w.B.log.pub.1 ∧
      f.origin.com.label = x.2.keyNo)]?, holding G V D.level w.B.log.pub.1 x.2.1 = f.origin ∧
      ∀ y ∈ w.z.2.sessions, y.1 = x.2.1.keyNo → w.z.2.Signed y.2.1 → y.2.2.1 ≠ f.msg := by
  obtain ⟨key, mk, hk, one⟩ : Given D.level w.B.log.pub f.origin := born.resolve_right fun ⟨_, _, _, _, _, _, _, u⟩ => J.mute _ _ _ u
  have lab : f.origin.com.label = key.keyNo := by rw [← hk]; rfl
  obtain ⟨keep, ek⟩ := J.keep
  have : ∃ j, (j, key) ∈ pubs w.z := by
    rw [J.pub, J.kept, ek] at mk
    simp only [List.mem_map, List.mem_filter] at mk
    obtain ⟨_, ⟨y, u, rfl⟩, rfl⟩ := mk
    exact ⟨y.1, List.mem_map.2 ⟨y, u.1, rfl⟩⟩
  obtain ⟨j, mj⟩ := this
  have lt := List.findIdx_lt_length_of_exists (p := fun x => decide (x.2 ∈ w.B.log.pub.1 ∧ f.origin.com.label = x.2.keyNo)) ⟨_, mj, decide_eq_true ⟨mk, lab⟩⟩
  have ox := of_decide_eq_true (List.findIdx_getElem (w := lt))
  generalize (pubs w.z).findIdx _ = no at lt ox ⊢
  have lt' : no < w.z.2.stored.length := lt.trans_eq (List.length_map _)
  rw [show (pubs w.z)[no] = (w.z.2.stored[no].1, w.z.2.stored[no].2.1) from List.getElem_map _] at ox
  refine ⟨_, List.getElem?_eq_getElem lt', (one _ ox.1 (ox.2.symm.trans lab)).1, fun y my of sg e => ?_⟩
  obtain ⟨S, key', K, ts, past, b, ed, ne, of', ok⟩ := J.good.duty.waves y my
  let W := (Task.batch S key' K : Task G).signers
  have sub : W ⊆ G.members key'.committee := (filter_subset _ _).trans ok.1
  have many : G.threshold key'.committee ≤ #W := (ok.keepers_card hG).ge
  have asked (j) (m : j ∈ W) (u : j ∉ G.corrupt) : (j, key') ∈ w.B.kept ∧ w.B.log.Approved j ⟨holding G V D.level w.B.log.pub.1 key', W, f.msg, .attempts ts⟩ := by
    have sp : Sessions.Spoke w.z (j, y.2.1) := (sg j (by rw [ed]; exact mem_sdiff.2 ⟨m, u⟩)).imp (fun ⟨τ, mτ, e₁, e₂⟩ => ⟨τ, mτ, Prod.ext e₁ e₂⟩)
      fun v => List.mem_map.1 v
    obtain ⟨u, d⟩ := J.signed _ sp S key' K ts _ b past ed ne
    obtain ⟨run, s⟩ := d (by rw [ed]; exact m)
    refine ⟨u, j, rfl, run, ?_⟩
    rw [show w.B.log.pub.1 = _ from J.pub, ← J.log, ← e]
    dsimp only at s; rw [ed] at s; exact s
  obtain ⟨j, mj, hj⟩ := exists_honest hG sub (ok.2.1.mono ok.1) many
  have mk' : key' ∈ w.B.log.pub.1 := by rw [J.pub]; exact List.mem_map.2 ⟨_, (asked j mj hj).1, rfl⟩
  obtain ⟨same, big⟩ := one key' mk' ((of'.trans of).trans (ox.2.symm.trans lab))
  have did (c) (m : c ∈ W) (u : ¬ w.B.log.Corrupt c) := (asked c m fun v => u ((J.bad c).2 v)).2
  refine new _ .first ⟨_, ⟨same, rfl⟩, ?_, fun c m u => did c m (honest_log.1 u), nofun⟩
  refine big.trans ((Nat.add_le_add_right many _).trans ((card_union_of_disjoint (s := W) (disjoint_left.2 fun c m v =>
    (mem_sdiff.1 v).2 (sub m))).symm.trans_le (card_le_card fun c m => mem_filter.2 ((mem_union.1 m).elim (fun m => ⟨?_, ?_⟩) fun m => ?_))))
  · rw [← same]; exact mem_filter.2 ⟨mem_univ _, key', mk', rfl, (mem_filter.1 (sub m)).2.symm⟩
  · by_cases u : w.B.log.Corrupt c
    exacts [.inr fun v => honest_log.1 v u, .inl (did c m u)]
  · have := mem_inter.1 (mem_sdiff.1 m).1
    exact ⟨this.1, .inr fun v => honest_log.1 v ((J.bad c).2 this.2)⟩
theorem judged_at (o : Oracles) (L : Log (layered D)) (f : Forgery (types G V)) : ∃ v : Prop,
    fixed o (verify hash ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig) = .pure v ∧ fixed o (judged' L f) =
      .pure (decide ((((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧ (model D).Protects L true f.origin) ∧ (model D).New L L.Approved false 4 f) ∧ Budget L ∧ Fed L)) := by
  obtain ⟨v, hv⟩ : ∃ v, fixed o (verify hash ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig) = .pure v := ⟨_, rfl⟩
  refine ⟨v, hv, ?_⟩
  show fixed o (.ask (.a _) fun A => (verify hash ⟨_, A, _⟩ f.msg f.sig >>= _) >>= _) = _
  rw [fixed]
  simp only [fixed_bind, hv, PMF.pure_bind, fixed_pure]
  exact congrArg _ (decide_eq_decide.2 Iff.rfl)
theorem last_step' (hG : G.Ok) (o : Oracles) (f : Forgery (types G V)) (J : w.Static m) : fixed o (judged' w.B.log f) true ≤
    fixed o (KeyOnly.stock false false (.forged ((pubs w.z).findIdx fun x => decide (x.2 ∈ w.B.log.pub.1 ∧ f.origin.com.label = x.2.keyNo)) f.msg f.sig) w.z.2) true := by
  obtain ⟨v, hv, e⟩ := judged_at o w.B.log f
  rw [e]
  by_cases u : (((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧ (model D).Protects w.B.log true f.origin) ∧ (model D).New w.B.log w.B.log.Approved false 4 f) ∧ Budget w.B.log ∧ Fed w.B.log
  swap; · simp [u]
  replace u := u.1
  obtain ⟨⟨j, key, sh⟩, hx, ho, fr⟩ := fresh_message' hG J u.1.2.1 u.2
  obtain ⟨mu, hm⟩ : ∃ mu, fixed o (digest hash (key.pk (o (.a key.rho))) f.msg) = .pure mu := ⟨_, rfl⟩
  have pk : key.pk (o (.a key.rho)) = ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ := by rw [← ho]; rfl
  refine (PMF.coe_le_one _ _).trans_eq (Eq.symm ?_)
  simp only [KeyOnly.stock, adversaryWins, Option.mem_def.1 hx, Option.elim, fixed_map]
  show ((fixed o (verify hash (key.pk (o (.a key.rho))) f.msg f.sig >>= _)).map _) true = _
  rw [fixed_bind, pk, hv, PMF.pure_bind, ← pk, fixed_bind, hm, PMF.pure_bind]
  refine (congrArg (· true) ((PMF.pure_map ..).trans (congrArg _ ?_))).trans (PMF.pure_apply_self _)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨u.1.1.1, fr⟩, by simpa [KeyOnly.Counts] using u.1.1.2⟩

/-! ## Calls of the oracle -/
theorem mark_at_top (s : Mid G) (g : Fix G) (l a b v) : s.markAt g l a b v = mark g s.keys l a b v := by
  unfold Mid.markAt Mid.mark mark; split <;> rfl
/-- No party seals on one hash under both labels. -/
theorem one_label (h : w.Inv m) (A : Apart w.s.seen) {l l' v j} (a : w.s.Gave l v j) (a' : w.s.Gave l' v j) : l = l' := by
  have two (a : w.s.Gave .view v j) (a' : w.s.Gave .failed v j) : False := by
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 ((h.seals.gave ..).1 a)
    obtain ⟨f', e'⟩ := Option.isSome_iff_exists.1 ((h.seals.gave ..).1 a')
    obtain ⟨t, x, r, H, at', -⟩ := h.records.view v j f e
    obtain ⟨t', x', v', H', at'', er, -⟩ := h.records.fail v j f' e'
    obtain ⟨nonces, -, n, -⟩ := at''.2.2.2.named
    exact at'.2.2.2.ne_rid A (er ▸ n)
  cases l <;> cases l'
  exacts [rfl, (two a a').elim, (two a' a).elim, rfl]
theorem ask_same (h : w.Inv m) (A : Apart w.s.seen) (x : Point G) :
    rights w.g (w.B.ask x) (w.z, w.u) = .pure (w.s.askAt w.g true x, w.z, w.u) := by
  cases x with
  | cover l y v i =>
    rw [Books.ask, Mid.askAt, Mid.ask]
    rcases e : w.B.pads.lookup (l, y, v, i) with _ | P
    · refine (top_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z S e₁ e₂
        rw [if_neg fun u => ?_]; · rfl
        have := (h.seals.pads l y v i z.2).2 ⟨S, e₂, by rw [e₁, ← u.2.1], u.2.2⟩
        rw [e] at this; cases this
      · rfl
    · obtain ⟨S, e₁, e₂, e₃⟩ := (h.seals.pads l y v i P).1 e
      simp only [e₁, e₂, e₃, and_self, if_true]; exact top_pure ..
  | markHash v j i y =>
    rw [Books.ask, Mid.askAt, Mid.ask]
    by_cases c : (v, j, i, y) ∈ w.B.left
    · obtain ⟨fr, l, gv, ey⟩ := (h.seals.left ..).1 c
      rw [if_pos c]
      refine (top_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z e
        have mz := List.mem_of_find?_eq_some e
        have ez : z.1.2 = (v, j) := by simpa using List.find?_some e
        have gz : w.s.Gave z.1.1 v j := by rw [Mid.Gave, ← ez, h.seals.formed z mz]; rfl
        rw [if_pos ⟨rfl, fr⟩, eval_bind, show eval w.g (w.s.mark z.1.1 j i v) = _ from mark_at_top .., if_pos (by rw [ey, one_label h A gv gz])]; rfl
      · rename_i e
        obtain ⟨S, eS⟩ := Option.isSome_iff_exists.1 gv
        obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 eS
        exact absurd (List.find?_eq_none.1 e ((l, v, j), S) (by rw [e']; simp)) (by simp)
    · rw [if_neg c]
      refine (top_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z e
        have mz := List.mem_of_find?_eq_some e
        have ez : z.1.2 = (v, j) := by simpa using List.find?_some e
        have gz : w.s.Gave z.1.1 v j := by rw [Mid.Gave, ← ez, h.seals.formed z mz]; rfl
        split_ifs with fr
        · rw [eval_bind, show eval w.g (w.s.mark z.1.1 j i v) = _ from mark_at_top .., if_neg fun ey => c ((h.seals.left ..).2 ⟨fr.2, _, gz, ey⟩)]; rfl
        · rfl
      · rfl
  | _ => rfl
end MoulinHelped.Sealed.OnBytes.Core
