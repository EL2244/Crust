import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyBase
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealPoints
open Common Refine.MoulinMajorityFull.Batch.Party _root_.Rust MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem drawGa_congr {s s' : ℕ → MoulinMajority.Stream} (h : ∀ j < 4, s j = s' j) (d : ℕ × ℕ) (i : ℕ) : drawGa s d i = drawGa s' d i := by
  have e : s (i % 4) = s' (i % 4) := h _ (Nat.mod_lt i (by norm_num))
  simp only [drawGa, e]

omit X in
theorem ditherOf_congr (r : Row) {s s' : ℕ → MoulinMajority.Stream} (h : ∀ j < 8, s j = s' j) : ditherOf r s = ditherOf r s' := by
  simp only [ditherOf, Prod.mk.injEq]
  exact ⟨funext fun i => drawGa_congr (fun j hj => h j (by omega)) _ _,
    funext fun i => drawGa_congr (s := after 4 s) (s' := after 4 s') (fun j hj => h (4 + j) (by omega)) _ _⟩

theorem mrel_tailOne {s : Stage} {bare : Bool} {t : MoulinMajority.Task G} {i : Party G} {x : link.Link} {H : Here G} (y : Landing G)
    (h : MRel s bare t i x H) : MRel s bare t i x (tailOneX H y) := by
  obtain ⟨⟨hx, hn, hb, hsl⟩, ht, hi, hst, hfit, hA, hS, hr64, htr, hlen⟩ := h
  exact ⟨⟨linkIs_tail hx _ _ _ _ _ _, hn, hb, hsl⟩, ht, hi, hst, hfit, hA.keep rfl rfl rfl rfl rfl,
    fun hd f hf => (hS hd f hf).keep rfl rfl rfl rfl, hr64, htr, hlen⟩

theorem octets_key_yields {H : Here G} (hn : H.l.n = 1) (b : Message G) (S : List (Party G)) :
    Yields X.toTables (H.entry b (.octets S)) ((H.l.task.partners H.l.party).flatMap (toldOf H)) := by
  have e : (H.l.task.partners H.l.party).flatMap (toldOf H) = List.flatten ((H.l.task.partners H.l.party).map fun j =>
      (X.toTables.call (.g (label "key") (encode (H.runs j :: H.l.sid :: (H.l.ends j).map (MoulinMajority.le 2 ∘ H.l.task.number))))).read 0 192) := by
    rfl
  rw [e]
  simp only [Here.entry, hn]
  exact gives_map _ (gives_mapM _ _ fun _ _ => gives_map _ (gives_fn _ _) _) _

theorem rounder_tailOne {H0 H' : Here G} (y : Landing G) (hR0 : RounderStart H0) (ht : H'.l.task = H0.l.task)
    (hs : H'.l.party = H0.l.party) (hr : H'.runs = H0.runs) (hsd : H'.seeds = H0.seeds) (hnm : H'.streams = H0.streams) :
    Audit.Rounder X.toTables (tailOneX H' y) := by
  obtain ⟨⟨sd1, sd2⟩, rk, ra, ru⟩ := hR0
  have hpad : ∀ w j a b, Audit.padStream X.toTables (tailOneX H' y) w j a b = Audit.padStream X.toTables H0 w j a b := by
    intro w j a b; simp only [Audit.padStream]
    rw [show (tailOneX H' y).runs = H0.runs from hr, show (tailOneX H' y).l.task = H0.l.task from ht]
  have hkeys : (tailOneX H' y).own.streams = H0.own.streams := by
    funext j; show (H'.streams j).getD 0 = (H0.streams j).getD 0; rw [hnm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show H'.seeds.length = H'.l.task.candidates; rw [hsd, ht]; exact sd1
  · show ∀ z ∈ H'.seeds, z.length = 64; rw [hsd]; exact sd2
  · show ∀ j ∈ H'.l.task.rounders.erase H'.l.party, (H'.runs j).length = 64; rw [ht, hs, hr]; exact rk
  · intro j hj n
    have hj' : j ∈ H0.l.task.rounders.erase H0.l.party := by rw [← ht, ← hs]; exact hj
    rw [hkeys]
    simp only [Audit.padAt, hpad]
    have := ra j hj' n
    simp only [Audit.padAt] at this
    rw [show (tailOneX H' y).l.party = H0.l.party from hs]
    exact this
  · intro j hj
    have hj' : j ∈ H0.l.task.rounders.erase H0.l.party := by rw [← ht, ← hs]; exact hj
    rw [hpad, hpad, show (tailOneX H' y).l.party = H0.l.party from hs, show (tailOneX H' y).l.task = H0.l.task from ht]
    exact ru j hj'
  · intro c hc
    have hcl : c < H'.seeds.length := by
      have : c < H0.l.task.candidates := by simpa [show (tailOneX H' y).l.task = H0.l.task from ht] using hc
      rw [hsd, sd1]; exact this
    show (dithersOf H').getD c 0 = _
    simp only [dithersOf]
    rw [List.getD_eq_getElem _ _ (by simpa using hcl), List.getElem_map, List.getElem_zipIdx]
    show ditherOf H'.l.task.roundingRow _ = ditherOf H'.l.task.roundingRow _
    apply ditherOf_congr
    intro j hj
    simp only [nth, dif_pos hj, Tables.gOf, Link.dither]
    rw [show (tailOneX H' y).seeds = H'.seeds from rfl, List.getD_eq_getElem _ _ hcl, Nat.zero_add]
    rfl

omit X in
theorem cut_b2 {l : Link G} {b : Bool} {common private' : Bytes} {x : Cut G} {S : List (Party G)}
    (hf : l.fields = [.deal false, .deal true, .octets S, .word 64]) (h : cutAt b l common private' = some x) :
    common.length = 64 ∧ x.word = common := by
  have e := cut_common_forms l.task [.deal false, .deal true, .octets S, .word 64]
  simp only [cutAt, hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, q, -, rfl⟩ := h
  rw [e] at hp
  have hforms : formsOf (·.common l.task) [.deal false, .deal true, .octets S, .word 64] = [([], 64)] := by
    simp [formsOf, Field.common]
  rw [hforms] at hp
  unfold cutBy at hp
  dsimp only at hp
  split_ifs at hp with c
  have hsz0 : Form.size ([] : Form) = 0 := by simp [Form.size]
  simp only [List.map_cons, List.map_nil, hsz0, zero_add] at c hp
  obtain rfl := Option.some.inj hp
  obtain ⟨c1, c2⟩ := c
  obtain ⟨⟨hl64, -⟩, -⟩ := List.forall₂_cons.1 c2
  simp only [pieces, List.flatten_cons, List.flatten_nil, List.append_nil] at c1 hl64
  refine ⟨by have := congrArg List.length c1; simp [hsz0] at this hl64; omega, ?_⟩
  simp [Cut.word, Cut.find, Field.senders, Field.common, pieces, c1]

omit X in
theorem batch_round_two {t : MoulinMajority.Task G} {S : Finset (Party G)} {kr : KeyInfo} {K : ℕ} (h : t = .batch S kr K) :
    t.rounds.getD 1 [] = .deal false :: .deal true :: [.octets t.partyList, .word 64] := by
  subst h; simp [Task.rounds]

omit X in
theorem per_half {c w : ℕ} (hw : 2 ≤ w) : ceilDiv c w ≤ c / 2 + 1 := by
  unfold ceilDiv
  apply Nat.div_le_of_le_mul
  have h1 : c ≤ 2 * (c / 2) + 1 := by omega
  have h2 : 2 * (c / 2) ≤ w * (c / 2) := Nat.mul_le_mul_right _ hw
  rw [Nat.mul_add, Nat.mul_one]; omega

omit X in
theorem best_min (P : ℕ) : ∀ n, 0 < n → ∀ j < n, Check.best P n + ceilDiv P (Check.best P n) ≤ 2 ^ j + ceilDiv P (2 ^ j)
  | 0, h, _, _ => absurd h (by omega)
  | 1, _, j, hj => by
    obtain rfl : j = 0 := by omega
    simp [Check.best_one]
  | n + 2, _, j, hj => by
    have ih := best_min P (n + 1) (by omega)
    rw [Check.best_succ P (by omega : 0 < n + 1)]
    split_ifs with hlt
    · rcases (show j = n + 1 ∨ j < n + 1 by omega) with rfl | hj'
      · exact le_rfl
      · exact le_trans hlt.le (ih j hj')
    · rcases (show j = n + 1 ∨ j < n + 1 by omega) with rfl | hj'
      · omega
      · exact ih j hj'

omit X in
theorem batch_counts (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) {S : Finset (Party G)} {kr : KeyInfo} (h : t = .batch S kr t.attempts) :
    t.attempts ≤ 32 ∧ Check.Sized t.plan ∧ (∀ b, ceilDiv (t.plan.count t b).1 t.width < 2 ^ 21 ∧
      ceilDiv (t.plan.count t b).2 t.width < 2 ^ 21) ∧
      (∀ b, (t.plan.count t b).1 ≤ 4194302 ∧ (t.plan.count t b).2 ≤ 4194302) := by
  have hw2 := pts_width_two hG ht
  cases t with
  | keygen ρ => cases h
  | reshare S' k' ρ => cases h
  | batch S' k' z =>
  obtain ⟨K, k, w⟩ := z
  obtain ⟨rfl, rfl⟩ : k = 0 ∧ w = 0 := by injection h with _ _ e; injection e with _ e1 e2; exact ⟨e1, e2⟩
  change (Task.batch S' k' K : MoulinMajority.Task G).Ok at ht
  obtain ⟨-, -, -, h4, h32, -⟩ := ht
  have hprod : (Task.batch S' k' K : MoulinMajority.Task G).plan.products = 72329 * K := rfl
  have hsized : Check.Sized (Task.batch S' k' K : MoulinMajority.Task G).plan := ⟨by rw [hprod]; omega, by rw [hprod]; omega⟩
  have hkk : (Task.batch S' k' K : MoulinMajority.Task G).plan.k1 + (Task.batch S' k' K : MoulinMajority.Task G).plan.k2 ≤ 2048 + 1132 := by
    have hb := best_min (Task.batch S' k' K : MoulinMajority.Task G).plan.products 17 (by norm_num) 11 (by norm_num)
    have hp : ceilDiv (Task.batch S' k' K : MoulinMajority.Task G).plan.products (2 ^ 11) ≤ 1132 := by
      unfold ceilDiv; apply Nat.div_le_of_le_mul; rw [hprod]; omega
    show Check.best _ 17 + ceilDiv _ (Check.best _ 17) ≤ _
    omega
  have hc : ∀ b, (Task.batch S' k' K : MoulinMajority.Task G).plan.count (.batch S' k' K) b = if b then (6130 * K + 2816 + 8, 5632 * K + 16)
      else (62716 * K + 3981 * K + 32 + 16 * (Task.batch S' k' K : MoulinMajority.Task G).plan.k1 +
        16 * (Task.batch S' k' K : MoulinMajority.Task G).plan.k2, 16) := fun b => by cases b <;> rfl
  have hcb : ∀ b, ((Task.batch S' k' K : MoulinMajority.Task G).plan.count (.batch S' k' K) b).1 ≤ 2200000 ∧
      ((Task.batch S' k' K : MoulinMajority.Task G).plan.count (.batch S' k' K) b).2 ≤ 2200000 := by
    intro b; rw [hc]; cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;> omega
  refine ⟨h32, hsized, fun b => ⟨?_, ?_⟩, fun b => ⟨(hcb b).1.trans (by norm_num), (hcb b).2.trans (by norm_num)⟩⟩
  · have := per_half (c := ((Task.batch S' k' K : MoulinMajority.Task G).plan.count (.batch S' k' K) b).1) hw2
    have := (hcb b).1; omega
  · have := per_half (c := ((Task.batch S' k' K : MoulinMajority.Task G).plan.count (.batch S' k' K) b).2) hw2
    have := (hcb b).2; omega

variable {H0 : Here G}

theorem party_deal_law (hS : Start H0) : DealLaw link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (At H0)
    H0.l.task H0.l.party H0.own none true nuOf := by
  intro x s more data sz o1 v3 v4 hAt hsz hmade hmore hthin hdata hlk hv3 hv4
  obtain ⟨hR, hF, hn, hpast, hown, -⟩ := hAt
  have hn1 : s.l.n = 1 := by omega
  have hown' : s.own = H0.own := hown le_rfl
  obtain ⟨S₀, kr, htb⟩ := hS.batch
  have hnh : ∀ S k ρ, H0.l.task ≠ .reshare S k ρ := fun S k ρ e => by rw [htb] at e; cases e
  have hR0 := hR
  obtain ⟨⟨hx, hn0, hb, hsl⟩, ht, hi, hst, hfit, hA, hSA, hr64, htr, hlenb⟩ := hR0
  obtain ⟨hK32, hsized, hc21, hcap⟩ := batch_counts hS.ok (ht ▸ hfit.task) htb
  have hK : H0.l.task.attempts ≤ 32 := by rw [htb] at hK32 ⊢; simpa [Task.attempts] using hK32
  have eo1 : o1 = some x := by simpa [link.Link.Insts.Moulin_majority_fullPrepRunning.link] using hlk.symm
  subst eo1
  have ev3 : x.key_hashes = ok v3 := by simpa [batch.key_hashes_of] using hv3
  have ev4 : v4 = alloc.vec.Vec.new U8 := by simpa [batch.fresh_of] using hv4.symm
  subst ev4
  have hr64' : ∀ j ∈ s.l.task.partners s.l.party, (s.runs j).length = 64 := by rw [ht, hi]; exact hr64
  have hv3' := (spec_ok _).1 (ev3 ▸ link.Link.key_hashes_spec (ht ▸ hfit) hx (by decide) hn0 hr64')
  have hfl := batch_round_two htb
  have hlen : data.val.length = [Field.octets H0.l.task.partyList, Field.word 64].length := by rw [hdata]; rfl
  have hk : ∀ b, DealKeys s b := fun b => dealKeys_congr (hS.dealKeys b) hF.t hF.party hF.named hF.runs
  rw [← hown']
  refine meets_weaken (partyDealMeets hS.ok hS.wide (s := .shows) (by decide) hR hn1 hnh hsz hsized ?pre hfl hmore hthin
    hlen ?sent ?unsent hk (by rw [hmade]; omega) hc21 (fun _ _ => rfl) hcap) (fun _ _ h => h) ?post
  case pre =>
    obtain ⟨s1, s2, s3, -, -⟩ := hsz
    refine ⟨by simp [sizesDealt, s1, s2], ?_⟩
    simp only [sizesDealt, Bool.false_eq_true, if_false, if_true, s1, s2, s3]
    rw [htb] at hK ⊢; simp only [Task.plan, Task.attempts] at hK ⊢; omega
  case sent =>
    intro k hk hs
    rcases k with _ | _ | k
    · simp only [hdata, List.getElem_cons_zero]
      rw [hv3']
      exact octets_key_yields hn1 _ _
    · simp [Field.senders] at hs
    · simp at hk
  case unsent =>
    intro k hk hs
    rcases k with _ | _ | k
    · exfalso; apply hs
      obtain ⟨hme, hseat⟩ := place_party hx.place
      have hm : s.l.party ∈ allParties s.l.task := hseat ▸ List.getElem_mem hme
      have hnew : s.l.task.receivers = ∅ := by rw [ht, htb]; rfl
      rw [← ht, ← hi]
      simpa [Field.senders, allParties, Task.receiverList, hnew] using hm
    · simp [hdata]
    · simp at hk
  case post =>
    rintro r x' ⟨v1, v2⟩ ⟨pts, c, ld, y, H', pts0, rfl, hv, hv2, hR2, ⟨fs', hO⟩, hK', hyn, hnx, hnm, hpa, hnu, hsm, hdt⟩
    simp only at hv hv2
    subst hv2
    refine ⟨⟨mrel_tailOne y hR2, ⟨hK'.t.trans hF.t, hK'.party.trans hF.party, hK'.attempts.trans hF.attempts,
      hK'.start.trans hF.start, hK'.sid.trans hF.sid, hK'.bare.trans hF.bare, hK'.keys.trans hF.keys,
      hK'.runs.trans hF.runs, hK'.seeds.trans hF.seeds, hnm.trans hF.named⟩, ?_, ?_, fun h => absurd h (by omega), ?_⟩,
      pts, c, ld, (y.r, y.lst), pts0, rfl, hv, hsm, fun _ => hdt, fun h => absurd h (by decide), ?_⟩
    · show H'.l.n + 1 = 3; omega
    · show (y.r :: H'.past).length = H'.l.n; simp only [List.length_cons, hpa]; omega
    · refine ⟨fun _ hrd => ?_, fun h => absurd h (by omega)⟩
      have e1 : H'.l.task = H0.l.task := hK'.t.trans hF.t
      have e2 : H'.l.party = H0.l.party := hK'.party.trans hF.party
      refine rounder_tailOne y (hS.rounder ?_) e1 e2 (hK'.runs.trans hF.runs) (hK'.seeds.trans hF.seeds)
        (hnm.trans hF.named)
      have := hrd; rw [show (tailOneX H' y).l.party = H'.l.party from rfl, show (tailOneX H' y).l.task = H'.l.task from rfl,
        e1, e2] at this; exact this
    ·
      obtain ⟨⟨kept, common, private', hL, -, -, hcut⟩, -, -⟩ := hO
      have hF2 : ({ H'.l with n := y.n } : Link G).fields = [.deal false, .deal true, .octets H0.l.task.partyList, .word 64] := by
        rw [Link.fields, if_pos (show H'.l.attempts = 0 from hK'.attempts.trans htr)]
        show H'.l.task.rounds.getD y.n [] = _
        rw [hK'.t, hyn, hn1, ht]; exact batch_round_two htb
      obtain ⟨hlen64, hword⟩ := cut_b2 hF2 hcut
      rw [hF2] at hL
      have hsz0 : Form.size ([] : Form) = 0 := by simp [Form.size]
      have hc : CommonFits H'.l.task [.deal false, .deal true, .octets H0.l.task.partyList, .word 64] common := by
        simp [CommonFits, formsOf, Field.common, formsSize, hsz0, hlen64]
      obtain ⟨c3, e3, h3⟩ := spec_imp_exists (landed_common_spec hL hc 3#usize (by simp))
      have hb3 : bytes c3.val = common := by
        rw [h3]; simp [bytesOf, formsOf, fieldForms, formsSize, Field.common, hsz0, hlen64]
      have hl3 : c3.val.length = 64 := by simpa [bytes, hlen64] using congrArg List.length hb3
      refine ⟨Std.Array.make 64#usize c3.val (by simpa using hl3), ?_, ?_⟩
      · rw [e3]
        have e : c3 = (Std.Array.make 64#usize c3.val (by simpa using hl3)).to_slice := by
          rw [Slice.eq_iff, Array.val_to_slice, Array.make_val]
        rw [← e]
      · show bytes (Std.Array.make 64#usize c3.val _).val = H'.l.ditherSalt
        simp only [Array.make_val]; rw [hb3, hnu, hword]
end Refine.MoulinMajorityFull.Batch
