import MoulinTables.Witness.Engine.Top.Plan
import MoulinTables.Witness.Engine.Honest.MailSigns
import MoulinTables.Witness.Engine.When.Serve
import Common.Tools.RingRot

/-! # A signing run in the topmost game, in three rounds: the parts joined -/
noncomputable section
namespace MoulinTables.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Wire.Witness Wire.Clerk Opened Forest
open _root_.MoulinTables.Run.Frame Over Honest MoulinTables.Top SeedEngine.Specified.Witness
open MoulinCores (Valid commitment)
open MoulinCores.Run.Honest (answered mem_aside mem_unif)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {V : Build (F.setting ∅ C')} {L : Layers V} {G : Digests L}

/-- A signature under fixed functions is a possible result beside random oracles. -/
theorem mem_signing {σ : Type} {h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)} {H a b g N key msg u} {P : G.Player (Option Sig)} (hk : key ∈ (ideal Stock.key).support)
    {r sg} (hr : r ∈ (lawWith (step G H a b g h N key) P (({ fixed := True }, fun _ => none), u)).support) (e : r.1 = some sg) (hv : Valid H key.pub.pk msg sg)
    (hs : msg ∈ r.2.1.1.desk.book.signed) : (True, r.2.2) ∈ (lawWith h (signing G N P msg) u).support := by
  have eq {α : Type} (m : G.Code α) : (((m.via (answered g)).via (answered (V' := fun _ => Out) H)).via (answered b)).via (answered a) = plain G H a b g m := by
    rw [via_via, via_via, via_via, plain]; congr 1; funext x
    rcases x with (((x | x) | x) | x) | x <;> simp only [answered, via_call, via_pure]
  refine mem_aside (g := a) (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ ?_
  rw [lawWith_via]
  refine mem_aside (g := b) (fun z => by rcases z with ⟨_ | _ | _ | _ | _, _⟩ <;> exact PMF.mem_support_uniformOfFintype _) _ ?_
  rw [lawWith_via]
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [lawWith_via]
  refine mem_aside (g := g) law_full _ ?_
  rw [← lawWith_via, ← lawWith_via, ← lawWith_via, eq, plain, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    exact ⟨r, hr, rfl⟩
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, via_bind, via_accepts', Frame.hashed, via_call, accepts, verify_fixed, pure_bind, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)

/-- After a batch with a zero nonce, the shares of each place sum to zero. -/
def ZeroSums : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') write lead back (key : Key) υ (d rid : F.Dg) tb (a : F.Index) (s : F.Home) (ε : ℝ),
  p.Ok → F.R.Ok ε → F.Ok → a.val = 0 → F.name rid a = 0 → F.nonceSlot 0 = default → Mailed (truePlan X write lead back key υ d) key tb rid a s →
  nonceX ((tb.mix (table F C' υ)).src rid) a = 0 → ∃ (a₁ : p.Party → Fin (5 * 256) → ZMod (2 ^ 17)) (a₂ : p.Party → Fin (6 * 256) → ZMod (2 ^ (17 - 1))),
    (∀ j, (s.mine j).shares j 0 = (fun i => some (a₁ j i).val, fun i => some (a₂ j i).val)) ∧
    (∀ i, ∑ j ∈ p.wide 0 i, a₁ j i = 0) ∧ ∀ i, ∑ j ∈ p.narrow 0 i, a₂ j i = 0

theorem offset_small : ∃ o : Vec 5 ℤ, (∀ i, |o i| ≤ 1) ∧ modq o = -offset 0 := by
  have e : offset 0 = Pi.single 0 1 + Pi.single 256 1 := by simp [offset, rot_zero]
  refine ⟨fun i => if i = 0 ∨ i = 256 then -1 else 0, fun i => by dsimp only; split_ifs <;> simp, funext fun i => ?_⟩
  rw [e]
  by_cases a : i = 0
  · subst a; simp [modq, Pi.single_apply]
  · by_cases b : i = 256
    · subst b; simp [modq, Pi.single_apply]
    · simp [modq, Pi.single_apply, a, b]

theorem signs_of (st : Staged) (ch : Chooses) (ca : Cancels) (lo : Long) (at' : SignsAt) (dn : Down) (ba : Batch) (zs : ZeroSums)
    (hv : Verdict) (hk : KnownErrors) (hs : Shifts) : Signs := by
  intro p F C' X V L G z b₀ N r ε S d msg terms write lead back τ run c J ok most s₁ s₂ hS cS hN rk hr hT len lay rd P bk node pl fit inj loss onto many cf dev reads
  obtain ⟨key, hkey, h1, h2, ht⟩ := exists_key
  let H : Bytes → Out := fun _ => MoulinTables.Witness.answer
  have hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) := MoulinTables.Witness.answer_admitted.2
  have ft := fit_sampleInBall _ hc
  have hn := MoulinTables.Honest.nonce_reaches key 0 0 ({} : Vault p)
  obtain ⟨eo, κ₀, hw, pass⟩ := MoulinTables.Honest.kit_reaches hv hk J.profile key ft (hs _ _ h1 h2 ht ft) (MoulinTables.Honest.calm key 0) rfl rfl 0 0
    ⟨update ({} : Vault p).nonces 0 (MoulinTables.Honest.calm key 0), ({} : Vault p).kits, ({} : Vault p).coins, ({} : Vault p).shifts⟩ True
  let W : Vault p := ⟨update ({} : Vault p).nonces 0 (MoulinTables.Honest.calm key 0), update ({} : Vault p).kits 0 κ₀, ({} : Vault p).coins, ({} : Vault p).shifts⟩
  let a₀ : F.Index := ⟨0, most⟩
  let kk : KitKeys F.R := fun _ => ((0, 1), 0, 0)
  obtain ⟨t, υ, vn, vk, vc, keys, -⟩ := exists_streams (C' := C') lawTouch J.frame key a₀ 0 kk hn hw
  let rid : F.Dg := (Fintype.equivFin F.Dg).symm ⟨0, Fintype.card_pos⟩
  have nm : F.name rid a₀ = 0 := by simp [Frame.name, rid, a₀]
  have fits : (Honest.order (F := F) fun _ => d).Fits := by simp only [Order.Fits, Honest.order]; omega
  have ne : Nonempty p.Party := ⟨lead⟩
  have gd := ((programGood p F ∅ C' X J.frame J.rules).1.good (.inl (order fun _ => d)) _ (if_pos fits)).1
  let u₀ : F.Streams := Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)
  obtain ⟨g₀, seeds, name, off, src⟩ := ch _ V X.profile z.η z.most (.inl (order fun _ => d)) _ rid u₀ onto ok.most many ok.suffices' (if_pos fits) gd.shape.fair node
  obtain ⟨val, κ, hval, ⟨Z⟩⟩ := st _ V X.profile τ run g₀ seeds rfl ne ok.setup fit inj loss
  replace src := src val hval
  obtain ⟨s, rings, u, point, m, full⟩ := ba p F C' X V L G _ N ε key d rid write lead back τ run g₀ val κ Z a₀ t υ J ht rfl lay rd bk pl name off src
  set tb := (Specified.Witness.values g₀ val P).table
  have mix : (tb.mix (table F C' fun _ => υ)).src rid = u₀ := by
    show Setting.pick (G := F.setting ∅ C') (tb.src rid C') _ = _
    rw [src, show u₀ C' = t from if_pos rfl]; rfl
  simp only [update_self] at vn
  obtain ⟨named, Y, mv⟩ := moved J.frame rfl nm s₂ m fun c => by
    rw [mix]
    have := congrFun (congrArg (fun n : Nonce p.seeds => n.reply) vn) c
    refine this.symm.trans ?_
    have z {m : ℕ} (l : Fin m) (b) : Negacyclic.mul (Negacyclic.elt (0 : Vec m ℤ) l) b = 0 := funext fun i => by simp [Negacyclic.mul, Negacyclic.elt]
    simp [MoulinTables.Honest.calm, product, cross, z]
  obtain ⟨a₁, a₂, sh, z₁, z₂⟩ := zs p F C' X write lead back key _ d rid tb a₀ s ε J.profile J.rings J.frame rfl nm s₁ m
    (by rw [mix]; exact (congrArg (fun n : Nonce p.seeds => n.x) vn).symm)
  obtain ⟨o, small, ho⟩ := offset_small
  have sz := J.profile.sizes; have wd := J.profile.widths; have pn := J.profile.panels 0
  have s₃ : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s₄ : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  have le (T : Finset p.Party) : #T ≤ 256 := (card_le_univ T).trans ((Fintype.card_fin _).trans_le sz.1)
  obtain ⟨l₁, l₂⟩ := lo 17 c (p.T₁ - p.f) (p.T₂ - p.f) (.inl rfl) cf (by have := le (p.wide 0 0); have := pn.1 0; omega) (by have := le (p.narrow 0 0); have := pn.2 0; omega)
    (by rw [← dev]; linarith [wd.2.2.1]) (by rw [← dev]; linarith [wd.2.2.2])
  obtain ⟨y, hy, y₁, y₂⟩ := ca 17 c _ (p.wide 0) (p.narrow 0) a₁ a₂ o (.inl rfl) small l₁ l₂
    (fun i => ⟨card_pos.1 (by have := pn.1 i; omega), z₁ i⟩) fun i => ⟨card_pos.1 (by have := pn.2 i; omega), z₂ i⟩
  choose w hw' using fun j => reads.1 _ _ (hy j)
  obtain ⟨seed⟩ : Nonempty (p.Party ↪ L.Seed) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact reads.2)
  let a : (z : L.Ask) → z.Ans := fun | .pad .. => Classical.arbitrary _ | .seed _ j _ => seed j | .stream x => w (invFun seed x)
  let b : (z : Digests.Ask L) → G.Ans z := fun
    | (.inl _, _) => d | (.inr (.body _), _) => 0 | (.inr (.lock _ j k), _) => if k = 1 then response (R := F.R) C'.1 {} {} 0 (fun _ => 2 ^ 21) 0 j else 0
    | (.inr (.shift ..), _) => MoulinTables.Honest.still | (.inr (.pad ..), _) => Classical.arbitrary _
  let g₁ : (z : Wire.Table F.R) → z.Val := fun | .hash z => hashOf G b z | .pads _ => 0 | .coinKeys _ => 0 | .kitKeys _ => kk
  let g : (z : Wire.Table F.R) → z.Val := fun
    | .pads (.step v) => padsOf G a b (fun e => κ e L.label) (.step v) - (shifted C'.1 g₁ Y (.pads (.step v)) : Sym2 p.Party → Terms F.R)
    | .pads l => padsOf G a b (fun e => κ e L.label) l
    | z => g₁ z
  have wide (B) : Wide ∅ C'.1 g B := fun _ v _ i _ hS => by
    show 2 ^ 21 ≤ size (centred (decode (R := F.R) ∅ v.list.signers fun j =>
      (if Named.accept C'.1 {} kk j = 1 then response (R := F.R) C'.1 {} {} 0 (fun _ => 2 ^ 21) 0 j else 0) -
        if (Named.seeds C'.1 {} kk j).1 = 1 then response (R := F.R) C'.1 {} {} 0 (fun _ => 2 ^ 21) 0 j else 0))
    rw [decode_congr (Z' := response (R := F.R) C'.1 {} {} 0 (fun _ => 2 ^ 21) 0) fun j _ => by
      by_cases c : j ∈ C'.1 <;> simp [Named.accept, Named.seeds, c, kk, response_zero J.rings], decode_response J.rings (empty_subset _) C'.2 hS, scale_zero, add_zero]
    exact le_trans (by decide +kernel) (natAbs_le_size _ 0)
  obtain ⟨-, -, -, -, desk, -⟩ := m
  have desk' : s.desk = { book := filled 0 p key.pub } := desk.trans (by erw [nm]; rfl)
  let Q := When.ending terms 0 F.R C'.1 N r S key.pub msg
  have law := dn p F C' V L G N ε H a b g₁ g _ _ Z.host key s rings u _ W Y seed Q J.profile J.rings desk' full
    (fun j hj => ⟨_, holds valuesOut J.frame (fun _ => rfl) rfl nm ⟨s₁, s₂⟩ (fun U z => by
      erw [mix]
      have : u₀ U = _ := if_neg z
      exact ⟨congrArg (·.1.seed) this, congrArg (·.1.guard) this, congrArg (·.1.toss) this⟩) (by erw [mix]; exact (show W.nonces 0 = MoulinTables.Honest.calm key 0 by simp only [W, update_self]).trans vn) (by erw [mix]; exact vk)
        (by erw [mix]; exact vc) (by erw [mix]; exact keys), mv j hj⟩) (fun _ => rfl)
    (fun l => by
      cases l with
      | step v => exact (congrArg₂ (· + ·) rfl (zero_add _).symm).trans (sub_add_cancel ..)
      | _ => rfl) (fun _ _ => rfl) (When.ending_after ..)
  have ys : (fun j => L.noise (a (.stream (seed j))) ((s.mine j).shares j 0)) = y := funext fun j => by
    show L.noise (w (invFun seed (seed j))) _ = _
    rw [leftInverse_invFun seed.injective j, sh j, hw' j]
  rw [ys, desk', show shiftOf G b = fun _ => MoulinTables.Honest.still from rfl] at law
  obtain ⟨e', he'⟩ := (lawWith (step G H a b g₁ Z.host N key) ((Q.via (lateOn _ _)).via (toTop G)) ((s, rings), u)).support_nonempty
  obtain ⟨e, he, ee⟩ := (PMF.mem_support_map_iff ..).1 (law ▸ (PMF.mem_support_map_iff ..).2 ⟨e', he', rfl⟩)
  obtain ⟨e₁, e₂, -⟩ : e.1 = e'.1 ∧ e.2 = e'.2.1.1.desk ∧ u = e'.2.2 := by simpa only [Prod.mk.injEq] using ee
  obtain ⟨sg, hσ, val', signed⟩ := at' p F.R C'.1 S N r ε H g key msg W terms y J.profile J.rings C'.2 J.frame.panels hS cS hN rk hr hT len h1 h2 hc wide
    (fun a => by dsimp only [W]; rw [update_apply]; split_ifs <;> rfl) rfl (fun w => by
      replace pass := pass.2 trivial
      unfold Vault.Passes
      dsimp only [W]
      rwa [update_self, update_self]) (fun i => (y₁ i).trans (congrFun ho i)) y₂ e he
  refine Z.pos _ ⟨_, mem_signing (H := H) (a := a) (b := b) (g := g₁) (r := (e'.1.2.bind (·.sig), e'.2)) hkey (mem_lawWith_seq.2 ⟨_, point H a b g₁, ?_⟩) (e₁ ▸ hσ) val' (e₂ ▸ signed)⟩
  rw [nm]
  exact mem_lawWith_map.2 ⟨e', he', rfl⟩

end MoulinTables.Run.Top
