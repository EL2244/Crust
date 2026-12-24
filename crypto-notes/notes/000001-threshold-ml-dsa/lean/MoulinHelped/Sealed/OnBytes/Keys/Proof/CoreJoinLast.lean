import MoulinHelped.Sealed.OnBytes.Keys.Proof.CoreJoinStart
import MoulinHelped.Sealed.OnBytes.Keys.Proof.CoreKeyRun
import MoulinHelped.Sealed.OnBytes.Proof.CoreTopLast
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals (pubs)
open MoulinHelped.Threshold
open scoped ENNReal
variable {w : Both W} {m : ℕ}

/-! ## The last step -/
theorem record_low (h : w.Inv m) {i} (hi : i ∉ G.corrupt) {y} (my : y ∈ (w.S.desk i).records) : ∃ x, (i, y.1, x) ∈ w.z.2.stored := by
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (id my)
  obtain ⟨-, o, v, H, a, -, wr, -⟩ := h.stores.made i hi z mz
  rw [Both.wrote, wrote] at wr
  split_ifs at wr with b
  have nb : ¬ isBatch o.t := fun c => b (by generalize o.t = t at c; cases t <;> first | rfl | cases c)
  obtain ⟨-, -, mem, -, -, -, com, -⟩ := key_wrote nb a.2.2.1 (a.1 ▸ a.2.2.2.1) wr
  exact (h.stores.game i hi _ my).1 i (mem_sdiff.2 ⟨by rw [com, ← a.1]; exact mem, hi⟩)
theorem stored_low (h : w.Inv m) {key} (s : Stored w.S.log key) : ∃ j, (j, key) ∈ pubs w.z := by
  obtain ⟨i, hi, y, my, rfl⟩ := h.stores.logged key s
  obtain ⟨x, mx⟩ := record_low h hi my
  exact ⟨i, List.mem_map.2 ⟨_, mx, rfl⟩⟩
/-- One number of a key gives one public key. -/
theorem one_key (h : w.Inv m) {k k'} (s : Stored w.S.log k) (s' : Stored w.S.log k') (e : k'.keyNo = k.keyNo) : k'.rho = k.rho ∧ k'.t = k.t := by
  obtain ⟨_, u⟩ := stored_low h s; obtain ⟨_, u'⟩ := stored_low h s'
  obtain ⟨y, my, q⟩ := List.mem_map.1 u; obtain ⟨y', my', q'⟩ := List.mem_map.1 u'
  obtain ⟨r, mr, a₁, a₂, a₃⟩ := (h.stores.once y my).2.2.2; obtain ⟨r', mr', b₁, b₂, b₃⟩ := (h.stores.once y' my').2.2.2
  rw [show y.2.1 = k from congrArg Prod.snd q] at a₁ a₂ a₃; rw [show y'.2.1 = k' from congrArg Prod.snd q'] at b₁ b₂ b₃
  have := (h.stores.once r mr).2.2.1 r' mr' (b₁.trans (e.trans a₁.symm))
  exact ⟨by rw [← b₂, this, a₂], by rw [← b₃, this, a₃]⟩
/-- One number of a run gives one public part. -/
theorem one_run (h : w.Inv m) {k k'} (s : Stored w.S.log k) (s' : Stored w.S.log k') (e : k'.runNo = k.runNo) : k' = k := by
  obtain ⟨_, u⟩ := stored_low h s; obtain ⟨_, u'⟩ := stored_low h s'
  obtain ⟨y, my, q⟩ := List.mem_map.1 u; obtain ⟨y', my', q'⟩ := List.mem_map.1 u'
  have q₁ : y.2.1 = k := congrArg Prod.snd q
  have q₂ : y'.2.1 = k' := congrArg Prod.snd q'
  rw [← q₁, ← q₂] at e ⊢
  exact (h.stores.once y my).2.2.1 y' my' e
theorem fresh_message (hG : G.Ok) (h : w.Inv m) {f : Claim} (s : Stored w.S.log f.1) (new : ¬ Excused w.S.log f.1 f.2.1) : f.1 ∈ w.d.stored ∧
    ∃ x ∈ w.z.2.stored[(pubs w.z).findIdx fun x => decide (x.2 = f.1)]?, x.2.1 = f.1 ∧
      ∀ y ∈ w.z.2.sessions, y.1 = f.1.keyNo → w.z.2.Signed y.2.1 → y.2.2.1 ≠ f.2.1 := by
  obtain ⟨j, mj⟩ := stored_low h s
  have lt := List.findIdx_lt_length_of_exists (p := fun x => decide (x.2 = f.1)) ⟨_, mj, decide_eq_true rfl⟩
  have ox := of_decide_eq_true (List.findIdx_getElem (w := lt))
  refine ⟨by rw [h.static.tidy.stored]; obtain ⟨y, my, e⟩ := List.mem_map.1 mj; exact List.mem_map.2 ⟨y, my, congrArg Prod.snd e⟩, ?_⟩
  generalize (pubs w.z).findIdx _ = no at lt ox ⊢
  have lt' : no < w.z.2.stored.length := lt.trans_eq (List.length_map _)
  rw [show (pubs w.z)[no] = (w.z.2.stored[no].1, w.z.2.stored[no].2.1) from List.getElem_map _] at ox
  refine ⟨_, List.getElem?_eq_getElem lt', ox, fun y my of sg e => new ?_⟩
  obtain ⟨S, key', K, ts, b, past, ed, ne, of', ok⟩ := h.static.tidy.waves y my
  let T := (Task.batch S key' K : Task G).signers
  have sub : T ⊆ G.members key'.committee := (filter_subset _ _).trans ok.1
  have card : #T = G.threshold key'.committee := ok.keepers_card hG
  have many : G.threshold key'.committee ≤ #T := card.ge
  have asked (j) (m : j ∈ T \ G.corrupt) : Stored w.S.log key' ∧ w.Did j (Both.asks (W := W) key' T f.2.1 ts) := by
    have sp : Sessions.Spoke w.z (j, y.2.1) := (sg j (by rw [ed]; exact m)).imp (fun ⟨τ, mτ, e₁, e₂⟩ => ⟨τ, mτ, Prod.ext e₁ e₂⟩)
      fun v => List.mem_map.1 v
    obtain ⟨u, d⟩ := h.static.signed _ sp S key' K ts _ b past ed ne
    have d := d (by rw [ed]; exact (mem_sdiff.1 m).1)
    dsimp only at d; rw [ed, e] at d
    exact ⟨u, d⟩
  obtain ⟨j, mj, hj⟩ := exists_honest hG sub (ok.2.1.mono ok.1) many
  have st := (asked j (mem_sdiff.2 ⟨mj, hj⟩)).1
  have one := one_key h s st (of'.trans of)
  exact ⟨key', T, ts, st, of'.trans of, one.1, one.2, sub, card, fun j m => ⟨j, rfl, (asked j m).2⟩⟩
theorem judged_at (o : Oracles) (L : Log (layered W)) (f : Claim) : ∃ v : Prop,
    fixed o (verify hash ⟨f.1.rho, o (.a f.1.rho), high f.1.t⟩ f.2.1 f.2.2) = .pure v ∧ fixed o (judged' L f) =
      .pure (decide ((v ∧ KeyOnly.weight f.2.2.h ≤ 55) ∧ Stored L f.1 ∧ ¬ Excused L f.1 f.2.1 ∧ Budget L ∧ Capped L)) := by
  obtain ⟨v, hv⟩ : ∃ v, fixed o (verify hash ⟨f.1.rho, o (.a f.1.rho), high f.1.t⟩ f.2.1 f.2.2) = .pure v := ⟨_, rfl⟩
  refine ⟨v, hv, ?_⟩
  show fixed o (.ask (.a _) fun A => (verify hash ⟨_, A, _⟩ f.2.1 f.2.2 >>= _) >>= _) = _
  rw [fixed]
  simp only [fixed_bind, hv, PMF.pure_bind, fixed_pure]
  exact congrArg _ (decide_eq_decide.2 Iff.rfl)
theorem last_step (hG : G.Ok) (o : Oracles) (f : Claim) (h : w.Inv m) : fixed o (judged' w.S.log f) true ≤ fixed o (KeyOnly.stock false false
    (.forged (if f.1 ∈ w.d.stored then (pubs w.z).findIdx fun x => decide (x.2 = f.1) else (pubs w.z).length) f.2.1 f.2.2) w.z.2) true := by
  obtain ⟨v, hv, e⟩ := judged_at o w.S.log f
  rw [e]
  by_cases u : (v ∧ KeyOnly.weight f.2.2.h ≤ 55) ∧ Stored w.S.log f.1 ∧ ¬ Excused w.S.log f.1 f.2.1 ∧ Budget w.S.log ∧ Capped w.S.log
  swap; · simp [u]
  obtain ⟨st, ⟨j, key, sh⟩, hx, rfl, fr⟩ := fresh_message hG h u.2.1 u.2.2.1
  obtain ⟨mu, hm⟩ : ∃ mu, fixed o (digest hash (f.1.pk (o (.a f.1.rho))) f.2.1) = .pure mu := ⟨_, rfl⟩
  refine (PMF.coe_le_one _ _).trans_eq (Eq.symm ?_)
  simp only [KeyOnly.stock, adversaryWins, if_pos st, Option.mem_def.1 hx, Option.elim, fixed_map]
  show ((fixed o (verify hash (f.1.pk (o (.a f.1.rho))) f.2.1 f.2.2 >>= _)).map _) true = _
  rw [fixed_bind, show fixed o (verify hash (f.1.pk (o (.a f.1.rho))) f.2.1 f.2.2) = .pure v from hv, PMF.pure_bind, fixed_bind, hm, PMF.pure_bind]
  refine (congrArg (· true) ((PMF.pure_map ..).trans (congrArg _ ?_))).trans (PMF.pure_apply_self _)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨u.1.1, fr⟩, by simpa [KeyOnly.Counts] using u.1.2⟩

/-! ## Calls of the oracles and of the KEM -/
theorem mark_top (s : Mid G) (g : Fix G) (i κ l j out v) : s.markAt g i κ l j out v = mark g s.keys i κ l j out v := by
  unfold Mid.markAt Mid.mark mark; dsimp only; split
  · cases κ j <;> rfl
  · rfl
theorem named_top {seen : Seen G} {sends κ₀ o v H} (h : Tied seen sends κ₀ o v H) :
    (∃ nonces, (.inl (.rid o.t nonces), o.x.rid) ∈ seen) ∧ ∃ u r list, (.inl (.view u r list), v) ∈ seen := by
  induction h with
  | batch nonces list _ _ _ _ a b => exact ⟨⟨_, a⟩, _, _, _, b⟩
  | key nonces list _ _ _ _ _ a b => exact ⟨⟨_, a⟩, _, _, _, b⟩
  | next _ _ _ _ _ _ _ _ b ih => exact ⟨ih.1, _, _, _, b⟩
/-- No party seals on one hash under both labels. -/
theorem one_label (h : w.Inv m) (A : w.s.seen.Apart) {l l' v j} (a : w.s.Gave l v j) (a' : w.s.Gave l' v j) : l = l' := by
  have two (a : w.s.Gave .view v j) (a' : w.s.Gave .failed v j) : False := by
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 ((h.seals.gave ..).1 a)
    obtain ⟨f', e'⟩ := Option.isSome_iff_exists.1 ((h.seals.gave ..).1 a')
    obtain ⟨o, r, H, ⟨-, -, -, -, ⟨_, -, t⟩, -⟩, -⟩ := h.records.view v j f e
    obtain ⟨o', v', H', ⟨-, -, -, -, ⟨_, -, t'⟩, -⟩, -, er, -⟩ := h.records.fail v j f' e'
    obtain ⟨-, _, _, _, n⟩ := named_top t
    obtain ⟨⟨_, n'⟩, -⟩ := named_top t'
    cases A.eq n (er ▸ n')
  cases l <;> cases l'
  exacts [rfl, (two a a').elim, (two a' a).elim, rfl]
theorem ask_same (h : w.Inv m) (A : w.s.seen.Apart) (x : Point G) (σ) : rights w.g (w.B.ask x) σ = .pure (w.s.askAt w.g true x, σ) := by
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
    have found {z} (e : (w.s.formed.find? fun z => z.1.2 = (v, i)) = some z) : w.s.formed.lookup (z.1.1, v, i) = some z.2 := by
      have ez : z.1.2 = (v, i) := by simpa using List.find?_some e
      rw [← ez]; exact h.seals.formed z (List.mem_of_find?_eq_some e)
    by_cases c : (v, j, i, y) ∈ w.B.left
    · obtain ⟨fr, l, x, ex, mt, ey⟩ := (h.seals.left ..).1 c
      rw [if_pos c]
      refine (top_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z e
        have fz := found e
        obtain rfl : l = z.1.1 := one_label h A (by rw [Mid.Gave, ex]; rfl) (by rw [Mid.Gave, fz]; rfl)
        obtain rfl : x = z.2 := Option.some.inj (ex.symm.trans fz)
        rw [if_pos ⟨rfl, fr, mt⟩, eval_bind, show eval w.g (w.s.mark i z.2.2 z.1.1 j false v) = _ from mark_top .., if_pos ey]; rfl
      · rename_i e
        obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 ex
        exact absurd (List.find?_eq_none.1 e ((l, v, i), x) (by rw [e']; simp)) (by simp)
    · rw [if_neg c]
      refine (top_cell ..).trans (congrArg (fun u => PMF.pure (u, _)) ?_)
      split
      · rename_i z e
        split_ifs with fr
        · rw [eval_bind, show eval w.g (w.s.mark i z.2.2 z.1.1 j false v) = _ from mark_top ..,
            if_neg fun ey => c ((h.seals.left ..).2 ⟨fr.2.1, _, _, found e, fr.2.2, ey⟩)]; rfl
        · rfl
      · rfl
  | _ => exact top_ask ..
theorem more_same (h : w.Inv m) (x : More G) (σ) : rights w.g (w.B.more x) σ = .pure (eval w.g (w.s.more x), σ) := by
  cases x with
  | half k i j y => rw [Books.more, Mid.more, h.names.learnt]; split_ifs <;> exact top_extra ..
  | _ => exact top_extra ..
/-- The relation reads who knows which ciphertext in two fields alone. -/
theorem Both.Inv.told (h : w.Inv m) (knows learnt) :
    Both.Inv { w with s := { w.s with knows := knows, learnt := learnt }, B := { w.B with knows := knows, learnt := learnt } } m :=
  ⟨{ h.static with }, { h.names with knows := rfl, learnt := rfl }, { h.stores with }, { h.seals with }, { h.records with }, { h.tags with },
    { h.phases with }, { h.runs with }, { h.pads with }, h.procs⟩
theorem kem_same (h : w.Inv m) (c x σ) : ∃ y knows learnt, eval w.g (w.s.kem c x) = (y, { w.s with knows := knows, learnt := learnt }) ∧
    rights w.g (w.B.kem c x) σ = .pure ((y, { w.B with knows := knows, learnt := learnt }), σ) := by
  cases x with
  | encaps j y => exact ⟨_, _, _, rfl, (top_map _ (top_extra ..)).trans (by rw [h.names.knows, h.names.learnt])⟩
  | secret j y =>
    rw [Books.kem, Mid.kem, h.names.knows]
    split_ifs
    · exact ⟨_, _, _, rfl, (top_map _ (top_extra ..)).trans (by rw [h.names.learnt])⟩
    · exact ⟨0, w.s.knows, w.s.learnt, rfl, (top_pure ..).trans (by rw [h.names.knows, h.names.learnt])⟩
end MoulinHelped.Sealed.OnBytes.Keys.Core
