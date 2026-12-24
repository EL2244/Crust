import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTopStart
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreRel
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Secret
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreMoves
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold MoulinMajority.Adaptive.Threshold
open scoped ENNReal
variable {w : Both D} {m : ℕ}

/-! ## The last step -/
theorem fresh_message' [Bad] (hG : G.Ok) (J : w.Static m) {f : Forgery (types G V)} (born : Given D.level w.B.log.pub f.origin) (new : ¬ Excused w.B.log f)
    (st : ∃ y ∈ w.S.recs, ¬ w.B.log.Corrupt y.1 ∧ y.2.1.keyNo = f.origin.com.label) : ∃ x ∈ w.z.2.stored[(pubs w.z).findIdx fun x => decide (x.2 ∈ w.B.log.pub.1 ∧
      f.origin.com.label = x.2.keyNo ∧ x.1 ∉ w.B.vault.fallen)]?, holding G V D.level w.B.log.pub.1 x.2.1 = f.origin ∧ x.1 ∉ G.corrupt ∧
      ∀ y ∈ w.z.2.sessions, y.1 = x.2.1.keyNo → w.z.2.Signed y.2.1 → y.2.2.1 ≠ f.msg := by
  obtain ⟨key, mk, hk, one⟩ := born
  have lab : f.origin.com.label = key.keyNo := by rw [← hk]; rfl
  obtain ⟨keep, ek⟩ := J.keep
  have fl (i) : i ∈ w.B.vault.fallen ↔ i ∈ G.corrupt := by rw [J.vault]; exact J.fallen i
  obtain ⟨y₀, m₀, c₀, l₀⟩ := st
  have mj : (y₀.1, y₀.2.1) ∈ pubs w.z := List.mem_map.2 ⟨y₀, (List.mem_filter.1 (ek ▸ m₀)).1, rfl⟩
  have lt := List.findIdx_lt_length_of_exists (p := fun x => decide (x.2 ∈ w.B.log.pub.1 ∧ f.origin.com.label = x.2.keyNo ∧ x.1 ∉ w.B.vault.fallen))
    ⟨_, mj, decide_eq_true ⟨by rw [J.pub, J.kept, List.map_map]; exact List.mem_map.2 ⟨y₀, m₀, rfl⟩, l₀.symm, fun u => c₀ ((J.bad _).2 ((fl _).1 u))⟩⟩
  have ox := of_decide_eq_true (List.findIdx_getElem (w := lt))
  generalize (pubs w.z).findIdx _ = no at lt ox ⊢
  have lt' : no < w.z.2.stored.length := lt.trans_eq (List.length_map _)
  rw [show (pubs w.z)[no] = (w.z.2.stored[no].1, w.z.2.stored[no].2.1) from List.getElem_map _] at ox
  refine ⟨_, List.getElem?_eq_getElem lt', (one _ ox.1 (ox.2.1.symm.trans lab)).1, fun u => ox.2.2 ((fl _).2 u), fun y my of sg e => ?_⟩
  obtain ⟨S, key', K, ts, past, ed, ne, of', ok⟩ := J.good.duty.waves y my
  have asked (j) (m : j ∈ S) (u : j ∉ G.corrupt) : (j, key') ∈ w.B.kept ∧ w.B.log.Approved j ⟨holding G V D.level w.B.log.pub.1 key', S, f.msg, .attempts ts⟩ := by
    obtain ⟨τ, mτ, e₁, e₂⟩ := sg j (by rw [ed]; exact mem_sdiff.2 ⟨m, u⟩)
    obtain ⟨u, run, s⟩ := J.signed τ mτ S key' K ts _ past (e₂.trans ed) ne
    exact ⟨e₁ ▸ u, j, rfl, run, by rw [show w.B.log.pub.1 = _ from J.pub, ← J.log]; exact e₁ ▸ e ▸ s⟩
  obtain ⟨j, mj, hj⟩ := exists_honest hG ok
  have mk' : key' ∈ w.B.log.pub.1 := by rw [J.pub]; exact List.mem_map.2 ⟨_, (asked j mj hj).1, rfl⟩
  have no' : key'.keyNo = key.keyNo := (of'.trans of).trans (ox.2.1.symm.trans lab)
  exact new ⟨key', mk', no'.trans lab.symm, S, ts, ok.1, ok.2.2.1, fun c m u => (one key' mk' no').1 ▸ (asked c m fun v => u ((J.bad c).2 v)).2⟩
theorem judged_at (o : Oracles) (s : Seats D) (f : Forgery (types G V)) : ∃ v : Prop,
    fixed o (verify hash ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig) = .pure v ∧ fixed o (judged' f s) =
      .pure (decide ((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧ Given D.level s.log.pub f.origin ∧ ¬ Excused s.log f ∧ (Budget s.log ∧ Fed s.log) ∧
        ∃ y ∈ s.recs, ¬ s.log.Corrupt y.1 ∧ y.2.1.keyNo = f.origin.com.label)) := by
  obtain ⟨v, hv⟩ : ∃ v, fixed o (verify hash ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig) = .pure v := ⟨_, rfl⟩
  refine ⟨v, hv, ?_⟩
  show fixed o (.ask (.a _) fun A => (verify hash ⟨_, A, _⟩ f.msg f.sig >>= _) >>= _) = _
  rw [fixed]
  simp only [fixed_bind, hv, PMF.pure_bind, fixed_pure]
  exact congrArg _ (decide_eq_decide.2 Iff.rfl)
theorem judged_lost (o : Oracles) (f : Forgery (types G V)) (s : Seats D) (b : ¬ (Budget s.log ∧ Fed s.log)) : fixed o (judged' f s) true = 0 := by
  obtain ⟨v, -, e⟩ := judged_at o s f; rw [e]; exact PMF.pure_apply_of_ne _ _ (by simp [b])
/-- What the last step of the books sees. -/
abbrev looked (z : GameState G) : (OnlineMove.look (G := G)).Reply := (z.2.tags, z.2.runs.map (·.log.head?.elim .other (·.1.step)), pubs z)
theorem last_step' {z : Stand G} (hG : @Setup.Ok (Bad.of z.fallen) G) (o : Oracles) (f : Forgery (types G V)) (J : @Both.Static (Bad.of z.fallen) G V D w m)
    (ez : w.z = flat z) (cap : z.Capped) : fixed o (judged' f w.S) true ≤ fixed o (stock false false (forged D f (looked w.z) w.B) z) true := by
  let _ := Bad.of z.fallen
  obtain ⟨v, hv, e⟩ := judged_at o w.S f
  rw [e]
  by_cases u : (v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧ Given D.level w.S.log.pub f.origin ∧ ¬ Excused w.S.log f ∧ (Budget w.S.log ∧ Fed w.S.log) ∧
    ∃ y ∈ w.S.recs, ¬ w.S.log.Corrupt y.1 ∧ y.2.1.keyNo = f.origin.com.label
  swap; · rw [decide_eq_false u]; simp
  rw [J.log] at u
  obtain ⟨⟨j, key, sh⟩, hx, ho, st, fr⟩ := fresh_message' hG J u.2.1 u.2.2.1 u.2.2.2.2
  obtain ⟨mu, hm⟩ : ∃ mu, fixed o (digest hash (key.pk (o (.a key.rho))) f.msg) = .pure mu := ⟨_, rfl⟩
  have pk : key.pk (o (.a key.rho)) = ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ := by rw [← ho]; rfl
  refine (PMF.coe_le_one _ _).trans_eq (Eq.symm ?_)
  rw [forged]
  generalize List.findIdx _ _ = no at hx ⊢
  rw [ez] at hx fr
  have ct : z.Counts (.forged no f.msg f.sig) := ⟨cap, fun y my => by cases hx.symm.trans my; rwa [corrupt_of] at st⟩
  simp only [stock, Stand.wins, if_pos ct, adversaryWins, show z.s.stored[no]? = _ from hx, Option.elim, fixed_map]
  show ((fixed o (verify hash (key.pk (o (.a key.rho))) f.msg f.sig >>= _)).map _) true = _
  rw [fixed_bind, pk, hv, PMF.pure_bind, ← pk, fixed_bind, hm, PMF.pure_bind]
  refine (congrArg (· true) ((PMF.pure_map ..).trans (congrArg _ ?_))).trans (PMF.pure_apply_self _)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨u.1.1, fr⟩, u.1.2⟩

/-! ## The last step for secrets -/
theorem sighted_ends {z : Stand G} (o : Oracles) (a : Guess) (J : @Both.Static (Bad.of z.fallen) G V D w m) (ez : w.z = flat z) (cap : z.Capped) :
    fixed o (sighted a w.S) true ≤ fixed o (stock true false (naming D a (looked w.z) w.B) z) true := by
  let _ := Bad.of z.fallen
  obtain ⟨keep, ek⟩ := J.keep
  have pub : w.B.log.pub.1 = w.S.recs.map (·.2.1) := by rw [J.pub, J.kept, List.map_map]; rfl
  have at' {no y} (h : w.S.recs[no]? = some y) : z.s.stored[placeIn w.B.log.pub.1 (pubs w.z) no]? = some y := by
    rw [pub, ek]; rw [ek] at h; have := place_at h; rwa [ez] at this ⊢
  have ct {no y} (h : w.S.recs[no]? = some y) (c : ¬ w.S.log.Corrupt y.1) {o : Win} (e : o.place = placeIn w.B.log.pub.1 (pubs w.z) no) : z.Counts o :=
    ⟨cap, fun x mx => by
      rw [e] at mx; cases (at' h).symm.trans mx
      exact fun u => c (J.log ▸ (J.bad _).2 (by rwa [corrupt_of]))⟩
  cases a with
  | key no x =>
    simp only [sighted]
    cases h : w.S.recs[no]? with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some y =>
      by_cases c : w.S.log.Corrupt y.1
      · exact (PMF.pure_apply_of_ne _ _ (by simp [c])).trans_le zero_le
      rw [naming, Guess.win, stock, Stand.wins, if_pos (ct h c rfl)]
      simp only [adversaryWins, at' h, Option.elim, Win.Stock, decide_true, Bool.and_true]
      exact pure_le (·.1)
  | modP no x =>
    by_cases c : ∃ y ∈ w.S.recs[no]?, ¬ w.S.log.Corrupt y.1 ∧ x = both fun k => (y.2.2 k).1
    swap; · exact (PMF.pure_apply_of_ne _ _ (by simp only [c, false_and, decide_false]; nofun)).trans_le zero_le
    obtain ⟨y, h, c, e⟩ := c
    rw [naming, Guess.win, stock, Stand.wins, if_pos (ct h c rfl)]
    simp only [adversaryWins, Win.Stock, decide_true, Bool.and_true]
    exact pure_le fun _ => ⟨y, at' h, e⟩
  | modQ no x =>
    by_cases c : ∃ y ∈ w.S.recs[no]?, ¬ w.S.log.Corrupt y.1 ∧ ∀ k, x k = (y.2.2 k).2
    swap; · exact (PMF.pure_apply_of_ne _ _ (by simp only [c, false_and, decide_false]; nofun)).trans_le zero_le
    obtain ⟨y, h, c, e⟩ := c
    rw [naming, Guess.win, stock, Stand.wins, if_pos (ct h c rfl)]
    simp only [adversaryWins, Win.Stock, decide_true, Bool.and_true]
    exact pure_le fun _ => ⟨y, at' h, e⟩

/-! ## Calls of the oracle -/
variable [Bad]
/-- No party seals on one hash under both labels. -/
theorem one_label (h : w.Inv m) (A : Apart w.s.seen) {l l' v j} (a : w.s.Gave l v j) (a' : w.s.Gave l' v j) : l = l' := by
  have two (a : w.s.Gave .view v j) (a' : w.s.Gave .failed v j) : False := by
    obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨S', e'⟩ := Option.isSome_iff_exists.1 a'
    obtain ⟨t, x, H, td, -⟩ := h.records.shape _ _ _ _ e
    obtain ⟨t', nonces, n, -⟩ := h.records.shape _ _ _ _ e'
    exact td.ne_rid A n
  cases l <;> cases l'
  exacts [rfl, (two a a').elim, (two a' a).elim, rfl]
/-- A key with a fallen end is read. -/
theorem open_key {g : Fix G} {F z} {u : Shelf G} (st : Stocked g F u) {rid p} (o : p.1 ≤ p.2) (o' : Opened F p) :
    rights g (aid (.runKey rid p)) (z, u) = .pure (g (.inl (.key rid p)), z, u) := by
  show fixed g ((_ <$> up (Aid.serve (.runKey rid p) u)) >>= _) = _
  rw [Aid.serve]
  split_ifs with c c'
  · obtain ⟨y, my, e⟩ := st.out rid p c o o'
    rcases v : u.keys.find? fun z => (z.1, z.2.1) = (rid, p) with _ | y'
    · exact absurd (List.find?_eq_none.1 v y my) (by simp [e])
    have e' : (y'.1, y'.2.1) = (rid, p) := by simpa using List.find?_some v
    have := st.keys y' (List.mem_of_find?_eq_some v)
    cases e'
    rw [← this, v]; rfl
  · rfl
  · exact (c' (st.fallen ▸ o')).elim
theorem open_seeds {g : Fix G} {z} {u : Shelf G} {i s th} (o : i ∈ u.fallen) : rights g (aid (.seedsOf i s th)) (z, u) = .pure (g (.inl (.seeds i s th)), z, u) := by
  show fixed g ((_ <$> up (Aid.serve (.seedsOf i s th) u)) >>= _) = _
  rw [Aid.serve, if_pos o]; rfl
theorem ask_same (h : w.Inv m) (A : Apart w.s.seen) (x : Point G) :
    rights w.g (w.B.ask x) (w.z, w.u) = .pure (w.s.askAt w.g true x, w.z, w.u) := by
  rw [Books.ask, Mid.askAt, Mid.ask, h.static.vault]
  cases x with
  | keyed y u =>
    simp only [Vault.ask]
    split_ifs with c
    · cases u
      exacts [open_key h.static.stock c.1 c.2.1, rfl, rfl]
    · rfl
  | draw y s => simp only [Vault.ask]; cases w.s.vault.fallen.find? _ <;> rfl
  | nonce y i n | secret y i n =>
    simp only [Vault.ask]; cases w.s.vault.draws.find? _
    · rfl
    · dsimp only [Option.elim]; split_ifs <;> rfl
  | seeds y th i =>
    simp only [Vault.ask]
    rcases e : w.s.vault.draws.find? _ with _ | z
    · rfl
    dsimp only [Option.elim]; split_ifs
    · exact open_seeds (h.static.stock.fallen ▸ (h.static.fallen _).2 (h.static.draws z (List.mem_of_find?_eq_some e)))
    · rfl
  | cover l y v i =>
    simp only [Vault.ask]
    rcases e : w.B.pads.lookup (l, y, v, i) with _ | P
    · refine (rights_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z S e₁ e₂
        rw [if_neg fun u => ?_]; · rfl
        have := (h.seals.pads l y v i z.2).2 ⟨S, e₂, by rw [e₁, ← u.2.1], u.2.2⟩
        rw [e] at this; cases this
      · rfl
    · obtain ⟨S, e₁, e₂, e₃⟩ := (h.seals.pads l y v i P).1 e
      simp only [e₁, e₂, e₃, and_self, if_true]; exact rights_pure ..
  | markHash v j i y =>
    simp only [Vault.ask]
    have found {z} (e : w.s.formed.find? (fun z => z.1.2 = (v, i)) = some z) : w.s.Gave z.1.1 v i := by
      have ez : z.1.2 = (v, i) := by simpa using List.find?_some e
      rw [Mid.Gave, ← ez, h.seals.formed z (List.mem_of_find?_eq_some e)]; rfl
    by_cases c : (v, j, i, y) ∈ w.B.left
    · obtain ⟨fr, l, gv, out, ey⟩ := (h.seals.left ..).1 c
      rw [if_pos c]
      refine (rights_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z e
        cases one_label h A gv (found e)
        rw [if_pos ⟨trivial, fr, out⟩, eval_bind, if_pos (by exact ey)]; rfl
      · rename_i e
        obtain ⟨S, eS⟩ := Option.isSome_iff_exists.1 gv
        obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 eS
        exact absurd (List.find?_eq_none.1 e ((l, v, i), S) (by rw [e']; simp)) (by simp)
    · rw [if_neg c]
      refine (rights_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z e
        split_ifs with fr
        · rw [eval_bind, if_neg fun ey => c ((h.seals.left ..).2 ⟨fr.2.1, _, found e, fr.2.2, by exact ey⟩)]; rfl
        · rfl
      · rfl
  | _ => rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
