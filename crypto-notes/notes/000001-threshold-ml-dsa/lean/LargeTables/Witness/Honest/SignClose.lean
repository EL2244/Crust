import LargeTables.Witness.Honest.Noise

/-! # Honest runs at one point: Commit and one list, on messages -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine
open LargeTables.Wire hiding still quiet
open LargeTables.Wire.Calm LargeTables.Wire.Clerk
open MoulinTables (Name Item Sums Position Admitted committed digitError offset firstRank)
open MoulinTables.Honest (quiet still)
open MoulinCores (Valid commitment)
open LargeTables.Signer.Honest (Told PassAt Chosen plusAt pickAt firstAdmitted_eq quiet_rank quiet_chal quiet_formed completes' serve_late only_forM only_map only_call)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {key : KeyOnly.Key} {msg : Bytes} {C' S : Finset p.Party} {Q r : ℕ}

/-- The value w* of the quiet sums. -/
def taken (p : Profile) (r : ℕ) (key : KeyOnly.Key) : Moulin.Digits :=
  committed r key.1.2 (quiet key.1.2 0).1 (List.replicate (p.T₂ - 1) 0 ++ [(quiet key.1.2 0).2])
theorem told_signs (hp : p.Ok) (rk : p.rank = Moulin.ranked) (hr : digitError r p.T₂ ≤ 40000) (fine : Fine key)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) {V W : Vault p} (hm : V.masks 0 = 0)
    (pa : V.Passes key ⟨0, taken p r key, 0⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) {o}
    (t : Told H key (fun _ => still) V W ⟨S, msg, 0, [⟨0, taken p r key, 0⟩]⟩ [quiet key.1.2 0] o) : ∃ x ∈ o, ∃ y ∈ x.sig, Valid H key.pub.pk msg y := by
  set l : Listing p := ⟨S, msg, 0, [⟨0, taken p r key, 0⟩]⟩
  set x : Position := ⟨0, taken p r key, 0⟩
  have len : (List.replicate (p.T₂ - 1) (0 : Vec 6 Fq) ++ [(quiet key.1.2 0).2]).length = p.T₂ := by have := hp.sizes.2.2; simp; omega
  have hd : (List.replicate (p.T₂ - 1) (0 : Vec 6 Fq) ++ [(quiet key.1.2 0).2]).sum = (quiet key.1.2 (V.masks x.attempt)).2 := by simp [x, hm]
  have hw : x.commit = committed r key.1.2 (quiet key.1.2 (V.masks x.attempt)).1 (List.replicate (p.T₂ - 1) 0 ++ [(quiet key.1.2 0).2]) := by
    simp only [x, hm, taken]
  have r0 := quiet_rank (l := l) rk (len.symm ▸ hr) hd hw hc
  have c0 := quiet_chal (H := H) (l := l) rk (len.symm ▸ hr) hd hw
  have val := completes' (H := H) (l := l) x still 0 _ _ _ hd hw (quiet_formed rk (len.symm ▸ hr) hd hw fine.1 fine.2.1)
  have ch : Chosen H key (fun _ => still) V l 0 x 0 := ⟨rfl, r0⟩
  have ps : PassAt H key (fun _ => still) V l 0 := ch.pass.2 (by rw [show plusAt (fun _ => still) V l 0 = still from rfl, c0]; exact pa)
  rcases t with t | ⟨-, -, ⟨-, t⟩ | ⟨k, y, j, a, b, d, rfl⟩⟩
  · exact absurd (fun k hk e => by
      obtain rfl : k = 0 := by simpa [l] using hk
      simp [pickAt, ch.1, firstAdmitted_eq, ch.2] at e) t.1
  · exact absurd ps (t 0 (by simp [l]))
  · obtain rfl : k = 0 := by_contra fun c => d 0 (Nat.pos_of_ne_zero c) ps
    obtain rfl : x = y := Option.some.inj (ch.1.symm.trans a.1)
    obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans ch.2)
    have e : [quiet key.1.2 0].getD x.attempt 0 = quiet key.1.2 (V.masks x.attempt) := by simp [x, hm]
    rw [← e] at val
    exact ⟨_, rfl, _, if_pos val, val⟩

theorem offset_small (i) : centred (-offset 0) i = 0 ∨ centred (-offset 0) i = -1 := by
  have e : offset 0 = Pi.single 0 1 + Pi.single 256 1 := by simp [offset, rot_zero]
  simp only [centred, e, Pi.neg_apply, Pi.add_apply, Pi.single_apply]
  split_ifs with a b
  · exact absurd (a.symm.trans b) (by decide)
  · exact .inr (by decide +kernel)
  · exact .inr (by decide +kernel)
  · exact .inl (by simp)
/-- From the points of a zero nonce, a zero mask and a kit that passes, Commit and the list can end in a valid signature. -/
theorem closes {ν : MoulinTables.Shares → PMF Pair} (gives : Gives ν) (hp : p.Ok) (hR : R.Ok) (hf : #C' = p.f) (hS : #S = p.T) (hQ : 1 ≤ Q) (rk : p.rank = Moulin.ranked) (hr : digitError r p.T₂ ≤ 40000) (fine : Fine key)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) {s : Stock R} {mk} {N : Set Item}
    (lv : Lv ∅ C' key True Set.univ N mk 0 ∅ 0 ({}, s)) (coins : ∀ k < 2, .coin k ∈ N) (kits : ∀ k < 2, .kit k ∈ N) (att : .attempt 0 ∈ N)
    (m₁ : mk (.attempt 0) = some .waits) (m₂ : mk (.kit 0) = some .free) (m₃ : mk (.coin 0) = some .free) (hm : s.vault.masks 0 = 0)
    (pa : s.vault.Passes key ⟨0, taken p r key, 0⟩ (sampleInBall (H (commitment H key.pub.pk msg 0))))
    (calm : ∀ j, ((s.desk.mine j).attempt 0).x₁ = 0 ∧ ((s.desk.mine j).attempt 0).x₂ = 0) :
    ∃ z ∈ (lawWith (belowWith ν H (apart R C') ∅ Q C' key) (closing R r S key.pub msg 0 0) s).support,
      ∃ y ∈ z.1, Valid H key.pub.pk msg y ∧ msg ∈ z.2.desk.book.signed ∧ z.2.desk.book.key = some key.pub := by
  have two := hR.two
  have ne : (S \ ∅).Nonempty := by rw [sdiff_empty]; exact card_pos.1 (by omega)
  have ne' : (∅ : Finset p.Party)ᶜ.Nonempty := let ⟨j, _⟩ := ne; ⟨j, by simp⟩
  let named : Item → Named R := fun _ => .coin 0 0
  obtain ⟨o, ho, e, l₁, v₁⟩ : ∃ o ∈ (lawWith (under (belowWith ν H (apart R C') ∅ Q C' key) (clerk ∅ named 0)) (opening r key.pub 0) ({}, s)).support,
      o.1 = (quiet key.1.2 0, taken p r key) ∧ Lv ∅ C' key True Set.univ N (update mk (.attempt 0) (some .free)) (update 0 0 (taken p r key)) (insert 0 ∅) 1 o.2 ∧
        o.2.2.vault = s.vault := by
    refine (?_ : Reach True _ _).2 trivial
    refine (commit_with gives hp hR (empty_subset _) hf ne' lv att (by simp) m₁ hQ _ offset_small calm).seq fun x ⟨i, e₁, sx⟩ => ?_
    have q : x.1.getD 0 = quiet key.1.2 0 := by
      rw [sx, Option.getD_some, show s.vault.masks 0 = 0 from hm]
      simp only [quiet, modq_centred]
    have tk : committed r key.pub.1.2 (quiet key.1.2 0).1 (List.replicate (p.T₂ - 1) 0 ++ [(quiet key.1.2 0).2]) = taken p r key := by simp only [taken, Key.pub]
    simp only [q, tk]
    rw [q, tk]
    refine Reach.seq ?_ fun z (⟨i, e₂⟩ : Lv ∅ C' key True Set.univ N (update mk (.attempt 0) (some .free)) (update 0 0 (taken p r key)) (insert 0 ∅) 1 z.2 ∧
      z.2.2.vault = x.2.2.vault) => ?_
    · rw [law_only (E := fun | .inr (.take ..) => True | _ => False) (h' := host H (apart R C') ∅ Q C' key named 0)]
      · exact take_all i (Set.mem_insert _ _) m₁
      · rintro (_ | y) hy
        · exact hy.elim
        cases y <;> first | exact hy.elim | skip
        funext u
        rw [Calm.host, under, under, law_unsampled (by simp only [clerk]; exact only_map _ (only_call trivial))]
      · refine only_forM (fun _ => ?_) _
        exact ⟨trivial, fun _ => trivial⟩
    rw [lawWith_pure]
    exact .pure ⟨rfl, i, e₂.trans e₁⟩
  obtain ⟨b, b1, sh⟩ := l₁.knows.shared (n := 1) hR coins (fun k hk => kits k (by omega)) fun a ha => by obtain rfl := Nat.lt_one_iff.1 ha; exact att
  obtain rfl := b1 trivial
  let l : Listing p := ⟨S, msg, 0, [⟨0, taken p r key, 0⟩]⟩
  have fit : Fits ∅ C' key 1 o.2.2.vault 1 o.2.2.desk.mine l := ⟨hR, empty_subset _, hf, sh, hS, two_pos, by simp [l], by simp [l]⟩
  have sz : Sizes H (apart R C') ∅ key (fun _ => still) [quiet key.1.2 0] o.2.2.vault 1 l True := fun n y hy => by
    obtain rfl : y = ⟨0, taken p r key, 0⟩ := by simpa [l] using List.mem_of_getElem? hy
    have low : size (centred (([quiet key.1.2 0].getD 0 0).1 + o.2.2.vault.masks 0)) ≤ 512 := by
      rw [v₁, hm, show ([quiet key.1.2 0].getD 0 0).1 + 0 = -offset 0 by simp [quiet], size_neg]
      exact MoulinTables.Rate.size_offset 0
    have z := (z_small (H := H) (G := fun _ => still) (V := o.2.2.vault) fine.1 hy ([quiet key.1.2 0].getD 0 0).1).trans (add_le_add low le_rfl)
    refine ⟨z.trans_lt (by norm_num), fun _ u κ hκ short => ?_⟩
    rw [sum_congr rfl (g := fun j => weighted (R := R) l.signers j (0 - -bundled (R := R) C' (fun _ => 2 ^ 21) 0 j)) fun j hj => by
      rw [hκ j hj, show (1 : Name → Fin p.T → R.K) 0 = 1 from rfl, fit.ranked_one (mem_sdiff.1 hj).1]
      simp only [lockAt, keyAt, apart, if_true, add_zero, one_ne_zero, if_false], fit.wide, add_right_comm, IsShort] at short
    generalize _ + ([quiet key.1.2 0].getD 0 0).1 = t at z short
    have := size_add (t + fun _ => 2 ^ 21) (-t)
    rw [add_neg_cancel_comm, size_neg] at this
    have big : 2 ^ 21 ≤ size (centred (fun _ => 2 ^ 21 : Vec 5 Fq)) := le_trans (by decide +kernel) (natAbs_le_size _ 0)
    omega
  have ready : Signer.Honest.Ready key l ∅ o.2.2.desk.book := ⟨l₁.level.key, ⟨hS, by simp [l], by simp only [l, Profile.most]; split_ifs <;> simp,
    by simp [l, MoulinTables.Listing.items]⟩, ne, fun j _ => by
      obtain ⟨a, c⟩ := l₁.level.mark j (by simp)
      simp [l, Listing.all, MoulinTables.Listing.items, a, c, m₂, m₃]⟩
  obtain ⟨z, hz, ag⟩ := late_some (H := H) (g := apart R C') (C := ∅) (C' := C') (Q := Q) (key := key) (named := named)
    (e := fun a => ([quiet key.1.2 0].getD a 0).1) (serve_late (C := ∅) key.pub [quiet key.1.2 0] l [1]) (s := o.2) (G := fun _ => still)
    (by rw [l₁.shifts]; exact nofun)
  obtain ⟨sg, -, told, more⟩ := serve_run (named := named) (Q := Q) fit sz ready ⟨rfl, rfl, .refl _ _, fun _ _ x => x, fun _ => by rw [l₁.tally]; exact nofun⟩
    (by rw [l₁.tally]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩) [1] rfl z hz ⟨ag, .inl trivial⟩
  obtain ⟨x, hx, y, hy, val⟩ := told_signs hp rk hr fine hc (v₁ ▸ hm) (v₁ ▸ pa) told
  refine ⟨(some y, z.2.2), ?_, y, rfl, val, sg, (more x hx).1.frame.key.trans l₁.level.key⟩
  rw [closing, mem_lawWith_seq]
  refine ⟨((o.1, o.2.1), o.2.2), by rw [lawWith_serve]; exact (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩, ?_⟩
  rw [e]
  refine mem_lawWith_map.2 ⟨((z.1, z.2.1), z.2.2), ?_, by rw [hx]; exact congrArg (·, _) hy⟩
  rw [law_unsampled (only_serve (fun x T hx => only_mono (fun y hy => ?_) (clerk_late hx T).1) (serve_late ..) _), law_serve]
  · exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩
  · rcases y with _ | _ | _ | _ | _ | y
    iterate 5 exact trivial
    cases y <;> first | exact hy.elim | exact trivial

end LargeTables.Witness.Honest
