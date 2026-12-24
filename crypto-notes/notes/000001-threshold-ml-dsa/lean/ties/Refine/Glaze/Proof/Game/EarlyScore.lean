import Refine.Glaze.Proof.Game.EarlyReveal
/-! # Score follows the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

open Function
variable {G : Game} [Kit G] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}

theorem scoreFold_void {p : Pool} {picks drawn f b} : ∀ {n scores j},
    (History.scoreFold O Γ κ p picks drawn f b n).run = some (.ok (scores, j)) → ∀ k < n, picks[k]! = none → scores[k]! = 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro scores j h k hk hn
    unfold History.scoreFold at h
    rw [List.range_succ, List.foldlM_append] at h
    simp only [History.run_bind, List.foldlM_cons, List.foldlM_nil, History.run_pure] at h
    obtain ⟨⟨d, i⟩, h1, _, h2, rfl⟩ := h
    have l := (History.scoreFold_each h1).1
    dsimp only at h2
    split at h2
    · cases History.run_pure.1 h2
      rcases History.snoc_get (x := (0 : F)) l hk with ⟨hk, z⟩ | ⟨rfl, z⟩ <;> rw [z]
      exact ih h1 k hk hn
    · rename_i pk hp
      simp only [History.run_bind, History.run_pure] at h2
      obtain ⟨⟨o, i'⟩, -, h3⟩ := h2
      cases h3
      rcases History.snoc_get (x := o) l hk with ⟨hk, z⟩ | ⟨rfl, z⟩
      · rw [z]; exact ih h1 k hk hn
      · rw [hn] at hp; cases hp
theorem val_sub_sum {ι : Type} (S : Finset ι) (a : ZMod (2 ^ 10)) (f : ι → ZMod (2 ^ 10)) :
    (((a.val : ℤ) - ∑ j ∈ S, ((f j).val : ℤ)) % 2 ^ 10).toNat = (a - ∑ j ∈ S, f j).val := by
  have : (((a - ∑ j ∈ S, f j).val : ℕ) : ℤ) = ((a.val : ℤ) - ∑ j ∈ S, ((f j).val : ℤ)) % 2 ^ 10 := by
    rw [show (2 : ℤ) ^ 10 = ((2 ^ 10 : ℕ) : ℤ) from rfl, ← ZMod.val_intCast]
    simp
  rw [← this, Int.toNat_natCast]

theorem score_next (_hs : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m seed} (hf : Steered O Γ T s.1.1 σ (.score m seed))
    (e : σ.step O Γ κ (.score m seed) = some (y, σ')) : Next O Γ κ T i σ (.score m seed) y σ' s := by
  rcases onPool_cases e with ⟨rfl, -, rfl⟩ | ⟨p, p', hp, e1, rfl⟩
  · exact .stay hm rfl
  rcases keep_cases e1 with ⟨⟨_, rfl⟩, rfl⟩ | ⟨out, rfl, e2⟩
  all_goals clear e e1
  · exact .stay hm hp.symm
  obtain ⟨b, seeds, drawn, bd, opened, scores, j, h1, hb, h3, h4, h5, h6, h7, rfl, rfl⟩ := score_ok e2
  obtain ⟨K, hm⟩ := hm
  obtain ⟨id, h, r, H⟩ := hm p hp
  have g := hg p hp
  have hK : Γ.perBlock = G.ρ.K := K.sizes.2.2.2.2.1
  have hC : Γ.cells = 6 * 256 := by rw [Setting.cells, K.sizes.1]
  have hB : Γ.bits = 10 := K.sizes.2.2.1
  obtain ⟨n, pl⟩ := H.place K g
  have nb (b : ℕ) (k : Fin G.ρ.K) : Glaze.Game.number b k = b * Γ.perBlock + k := congrArg (b * · + k.val) hK.symm
  have req := score_request h1
  have sh := Parse.all_ok.1 h1
  simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at sh
  obtain ⟨_, _, a1, _, _, a2, _, _, a3, ⟨-, c1, c2⟩, rfl⟩ := sh
  rw [c1] at a2
  rw [c2] at a3
  have eb := (Parse.num_some.1 a2)
  obtain ⟨-, -, rfl⟩ := Parse.take_some.1 a1
  have bi : blockIn m = b := eb.2.1
  have agree := hf p hp drawn bd (bi ▸ h3) _ (by rw [← eb.2.2, List.drop_drop] at a3; exact a3) opened (bi ▸ h6)
  clear eb a1 a2 h1 c1 c2 e2
  obtain ⟨sd, hsd⟩ := exists_strs (S := h.set) ((Parse.many_shape a3).1.trans n) (Parse.many_shape a3).2.1
  have st := H.stages _ hb
  rw [h3] at st
  cases hst : h.stage b <;> rw [hst] at st <;> try exact st.elim
  swap
  · exact (st.2.2.1 h4).elim
  rename_i w ct
  obtain ⟨k1, k2, -, k3, k4, k5, k6⟩ := st
  rw [H.set.2.1] at k5
  let pads (k : Fin G.ρ.K) (l : Party G.ρ) : Pad 10 := if l ∈ h.set then T (.inr (.inl (.cellPad id l b (sd l) k))) else 0
  let W (k : Fin G.ρ.K) : Pad 10 := w.sums k - ∑ l ∈ h.set, pads k l
  have hW : opened = List.ofFn fun k => padList (W k) := by
    unfold openSums at h6
    rw [hK, hC, hB, k6, unpack_padded] at h6
    obtain ⟨_, ⟨rfl⟩, h6⟩ := Option.bind_eq_some_iff.1 h6
    obtain ⟨_, -, h6⟩ := Option.bind_eq_some_iff.1 h6
    cases h6
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun k a _ => ?_
    have hk : k < G.ρ.K := by rwa [List.length_map, List.length_range] at a
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine eq_padList (by rw [List.length_map, List.length_range]) fun t => ?_
    rw [getElem!_pos _ _ (by rw [List.length_map, List.length_range]; exact t.isLt), List.getElem_map, List.getElem_range,
      Honest.flat_get G.ρ.K (6 * 256) _ (fun k hk => (rowOf_ok _ k hk).1) hk t.isLt, rowOf, dif_pos hk, padList_get, n,
      Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe,
      range_across (g := fun l => ((pads ⟨k, hk⟩ l t).val : ℤ)), across_sum, val_sub_sum]
    · simp only [W, Pi.sub_apply, Finset.sum_apply]
    · intro l u a
      have z : padList (T (.inr (.inl (.cellPad id u b (sd u) ⟨k, hk⟩)))) = cellPad O.H (str id) u b (str (sd u)) k 1536 10 :=
        hT (.inr (.inl (.cellPad id u b (sd u) ⟨k, hk⟩)))
      rw [← H.set.1, a.get, hsd, a.get, ← H.named.1, ← z, padList_get]
      simp only [pads, if_pos a.mem]
  choose c hc ec using fun k : Fin G.ρ.K => agree (W k) (hW ▸ List.mem_ofFn.2 ⟨k, rfl⟩)
  obtain ⟨sl, se⟩ := History.scoreFold_each (show (History.scoreFold O Γ κ p _ drawn _ b Γ.perBlock).run = _ from h7)
  have sv := scoreFold_void (show (History.scoreFold O Γ κ p _ drawn _ b Γ.perBlock).run = _ from h7)
  have pk (k : Fin G.ρ.K) : (opened.map fun x => O.steer bd.mu x p.set.length)[k.val]! = O.steer bd.mu (padList (W k)) p.set.length := by
    rw [hW, getElem!_pos _ _ (by simp), List.getElem_map, List.getElem_ofFn]
  let o (k : Fin G.ρ.K) : Score := field.symm scores[k.val]!
  have eo : scores = List.ofFn fun k => field (o k) := List.ext_getElem (by simp [sl, hK]) fun k a _ => by
    simp only [List.getElem_ofFn, o, RingEquiv.apply_symm_apply, getElem!_pos scores k a]
  have emu : read (O.shake (read (O.shake s.1.1.pk.encode) 0 64 ++ w.msg)) 0 64 = bd.mu := by rw [k4, K.pk.2, K.pk.1]
  refine ⟨⟨(s.1.1, s.1.2.1.staged id h b (.scored ct c o), s.1.2.2), s.2, s.3⟩, ?_, K.keep rfl rfl rfl, ?_⟩
  · unfold Follows
    rw [if_neg (by simp)]
    refine ⟨id, h.set, .score id b sd, 0, .inner (.scores o), s, ?_, nofun, ?_, rfl, ?_, congrArg putF eo,
      rfl, fun id' a => .inl (staged_pools H.named.2.1 a), by simp⟩
    · show m = _
      rw [req, H.named.1, ← hsd]
    · intro q hq
      obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
      exact .inr ⟨H.named.1, H.set.1⟩
    · let f := stream O.H "glaze/score" [seed, p.id, two κ.id, two b]
      rw [show streamOf O κ (str id) (.score m seed) = some f by rw [streamOf, bi, H.named.1]]
      let : Source := ⟨fun p b => ∃ g ∈ some f, Read O G g p b⟩
      refine plain_of (x' := .inr (.score id b sd)) rfl (inner_of (.serve_const _ ?_))
      simp only [Glaze.Game.control, H.named.2.1, hst]
      refine .bind _ (.forMembers (fun l => T (.inr (.inl (.padCommit id l b (sd l))))) fun l _ => .call (op_ora _ _ _)) ?_
      rw [if_pos]
      · refine .bind _ (digest_may hT (fun y => .call (op_hash _ _ y)) _ _) ?_
        rw [emu]
        refine .bind (fun k => (c k, o k)) (.each _ fun k => ?_) (.pure _)
        refine .bind (pads k) (.forMembers _ fun l _ => .call (op_ora _ _ _)) (.bind (c k) ((May.dry (hc k)).mono fun x v a => ?_) ?_)
        · cases x <;> first | exact a.elim | (cases a; exact op_hash _ _ _)
        have hk : k.val < Γ.perBlock := k.isLt.trans_eq hK.symm
        have ek := ec k
        rw [← pk] at ek
        refine .map (o k) ?_ rfl
        rcases hp' : (opened.map fun x => O.steer bd.mu x p.set.length)[k.val]! with _ | pick <;> rw [hp'] at ek
        · obtain rfl' : c k = none := by simpa using ek
          rw [rfl']
          exact .of_eq (by simp only [o, sv k hk hp', map_zero]; rfl)
        · obtain ⟨u, hu, eu⟩ := Option.map_eq_some_iff.1 ek
          obtain ⟨units, _, _, ed, es⟩ := se k hk pick hp'
          obtain ⟨co, -, a, ha, ba⟩ := k1 k hk
          obtain ⟨hd, lat⟩ := k2 k hk
          have hS := H.set.1.trans g.set.1
          obtain rfl := K.half hS ba
          have law := (K.lawful _ hS).2.2.2 u _ lat
          rw [show chal u = pick.c from eu] at law
          rw [hu]
          refine .call (.bind (some (r.coins (Glaze.Game.number b k)).1) (.call ?_) ?_)
          · show May _ (adapt _ _ _ _ _) _
            simp only [adapt, Ask.pool, H.named.2.2]
            exact .pure _
          · simp only [nb, ha, hd]
            refine .map units (.sample _ ⟨f, rfl, .scored ed law⟩) (Prod.ext (field.injective ?_) rfl)
            simp only [o, RingEquiv.apply_symm_apply, es, ← co, map_add, map_intCast, coin]
      · intro l hl
        obtain ⟨u, a⟩ := at_of_mem hl
        have := History.opens_each h5 u (n ▸ a.lt)
        rw [getElem!_pos _ _ (by simpa [n] using a.lt), List.getElem_map, List.getElem_range, k5, a.get, ← H.set.1, a.get, hsd, a.get,
          ← H.named.1] at this
        exact (if_pos hl).trans <| str_inj.1 ((hT (.inr (.inl (.padCommit id l b (sd l))))).trans this)
  · rintro _ ⟨rfl⟩
    refine ⟨id, _, r, H.put g hb (by rw [h3]) (update_self ..) rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨k1, k2, ?_, k3, ?_, eo⟩⟩
    · have := g.blocks.2.2
      intro z
      have := congrArg List.length z
      simp [hW] at this
      omega
    · show List.map _ (List.map _ opened) = _
      rw [hW, List.map_ofFn, List.map_ofFn]
      exact congrArg _ (funext fun k => (ec k).symm)

end Refine.Glaze.Play
