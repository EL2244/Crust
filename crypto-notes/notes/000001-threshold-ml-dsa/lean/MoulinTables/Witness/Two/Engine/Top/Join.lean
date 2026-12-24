import MoulinTables.Witness.Two.Engine.Top.Plan
import MoulinTables.Witness.Engine.Top.Join
import MoulinTables.Witness.Two.Engine.Honest

/-! # A signing run in the topmost game, in two rounds: the parts joined -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Run.Frame Over Honest Honest.Mail MoulinTables.Top SeedEngine.Specified.Witness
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
  p.Ok → F.R.Ok ε → F.Ok → a.val = 0 → F.slot 0 = default → Mailed (truePlan X write lead back key υ d) key tb rid a s →
  nonceX ((tb.mix (table F C' υ)).src rid) a = 0 → let n := F.name rid a
  ∃ (a₁ : p.Party → Fin (5 * 256) → ZMod (2 ^ p.row.n)) (a₂ : p.Party → Fin (6 * 256) → ZMod (2 ^ (p.row.n - 1))),
    (∀ j, (s.mine j).shares j n = (fun i => some (a₁ j i).val, fun i => some (a₂ j i).val)) ∧
    (∀ i, ∑ j ∈ p.wide n i, a₁ j i = 0) ∧ ∀ i, ∑ j ∈ p.narrow n i, a₂ j i = 0

theorem eval_both {Tag D : Type} (h : Tag → List D → D) (f f' : Forest Tag) : (f.both f').eval h = f.eval h ++ f'.eval h := by
  induction f with
  | nil => rfl
  | cons t b r _ ih => simp only [Forest.both, Forest.eval, ih, List.cons_append]
/-- Some streams give an attempt with a zero nonce, a zero mask and three zero replies that passes, and the keys of given tables. -/
theorem wanted' (key : Key) (c : MoulinCores.Chal) (a : F.Index) (ck kk dd) (hp : p.Ok) (ok : F.Ok) (hc : MoulinTables.Fit c) (hs : ShortShift (shift c key.2)) :
    ∃ t υ, let u := streamsOf C' t υ; let x := attemptOf C' u key.2 a
      x.x = 0 ∧ x.mask = 0 ∧ x.reply = 0 ∧ x.Passes (arc p.row p.digit (x.value c)) ∧ Keyed C' u a ck kk dd := by
  obtain ⟨x, hx, x₀, x₁, x₂, x₃⟩ := quiet_attempt (Two.verdict coinTail) Two.knownErrors hp key.2 hc hs True
  have sp {β : Type} [Zero β] : spread (C' := C') (fun _ => (0 : β)) = 0 := funext fun i => by simp [spread]
  obtain ⟨l, -, -, r⟩ := coupled_right (lawTouch p F ∅ C' key.2 (fun _ => (default, 0)) (fun _ => ck) (fun _ => kk) dd ok)
    (b := (fun _ => x, fun _ => 0, (default, 0), 0)) (by
    simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨_, MoulinCores.Run.Honest.mem_each fun _ => ?_, _, MoulinCores.Run.Honest.mem_each fun _ => PMF.mem_support_uniformOfFintype _, _,
      PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, rfl⟩
    erw [sp]; exact hx)
  have e : x = _ := (r a).1
  exact ⟨_, l.2, by erw [← e]; exact x₀, by erw [← e]; exact x₁, by erw [← e]; exact x₂, by erw [← e]; exact x₃.2 trivial, (r a).2.2⟩
/-- The true keys give the accept keys of the first tables. -/
theorem bunch_keys {g : (z : Wire.Table F.R) → z.Val} {u : F.Streams} {a : F.Index} {n} (keys : Keyed C' u a (g (.coinKeys n)) (g (.keys n)) (g (.deltas (F.R.batch n)))) (l b) :
    Named.bunch ∅ C'.1 {} (Clerk.hiddenAt (keysOf g u a n) n) n l b = Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g n) n l b := by
  have side (l) : ((Clerk.hiddenAt (keysOf g u a n) n).1 l).2.2 = ((Clerk.hiddenAt g n).1 l).2.2 := by
    simp only [Clerk.hiddenAt, keysOf]; split_ifs <;> rfl
  have seeds (l) : Named.seeds C'.1 {} (Clerk.hiddenAt (keysOf g u a n) n) l = Named.seeds C'.1 {} (Clerk.hiddenAt g n) l := by
    simp only [Named.seeds, Clerk.hiddenAt, keysOf, if_true]
    split_ifs with c
    · rfl
    · exact Prod.ext ((keys l).1 c).1 ((keys l).1 c).2.1
  funext i; simp only [Named.bunch, Named.rho, Named.seedAt, seeds, side]

theorem signs_of (st : Staged) (ch : Chooses) (ca : Cancels) (lo : Long) (at' : SignsAt) (dn : Down) (ba : Batch) (zs : ZeroSums) : Signs := by
  intro p F C' X V L G z b₀ N r ε S d msg terms write lead back τ run c J ok most sl hS cS hN rk hr hT len lay rd P bk node pl fit inj loss onto many cf dev reads two
  obtain ⟨key, hkey, h1, h2, ht⟩ := exists_key
  let H : Bytes → Out := fun _ => MoulinTables.Witness.answer
  have hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) := MoulinTables.Witness.answer_admitted.2
  have ft := fit_sampleInBall _ hc
  let a₀ : F.Index := ⟨0, most⟩
  let n := F.name d a₀
  have fi : Honest.Fit X z.k N ε S key a₀ := ⟨J, rfl, sl, ⟨hS, cS⟩, hN, h1, ht⟩
  obtain ⟨d₁, ne₁⟩ := Fintype.exists_ne_of_one_lt_card two d
  let s₀ : Hidden F.R := (fun _ => ((0, 1), 0, 0, 0), 0)
  let far (j : p.Party) := response (R := F.R) C'.1 {} {} 0 (fun _ => 2 ^ 21) 0 j
  let g₀ : (z : Wire.Table F.R) → z.Val := fun
    | .hash (.bundle _ _ _ k) => fun _ => k | .keys _ => s₀.1 | .deltas _ => s₀.2 | .hash (.lock ..) => 0
    | .hash (.body ..) => 0 | .hash (.first ..) => 0 | .hash (.last ..) => 0 | .hash (.row ..) => 0 | .pads _ => 0 | .coinKeys _ => 0 | .rows .. => 0 | .tables .. => 0
  let b : (z : Digests.Ask L) → G.Ans z := fun
    | (.inl (.key m j true ρ), _) => if ρ = Named.bunch ∅ C'.1 {} s₀ m j true then d₁ else d
    | (.inl _, _) => d | (.inr (.body _), _) => 0 | (.inr (.lock _ j), ds) => if ds.getLast? = some d₁ then far j else 0
    | (.inr (.shift ..), _) => fun _ => 4 | (.inr (.pad ..), _) => Classical.arbitrary _
  let g₁ : (z : Wire.Table F.R) → z.Val := fun | .hash z => hashOf G b g₀ z | z => g₀ z
  have lock (v i j k) : g₁ (.hash (.lock v i j k)) = if k = Named.bunch ∅ C'.1 {} s₀ (attemptAt v i) j true then far j else 0 := by
    show (if (Forest.eval _ _).getLast? = some d₁ then far j else 0) = _
    rw [eval_both]
    refine if_congr ?_ rfl rfl
    show (_ ++ [if _ then d₁ else d]).getLast? = _ ↔ _
    rw [List.getLast?_concat, Option.some_inj]
    split_ifs with e
    exacts [iff_of_true rfl e, iff_of_false ne₁.symm e]
  have wide₁ (B) : Wide ∅ C'.1 g₁ B := fun _ v _ i _ hS => by
    obtain ⟨k, k₁, k₂⟩ : ∃ k ∈ F.R.garblers (attemptAt v i), k ∉ C'.1 :=
      not_subset.1 fun h => by have := card_le_card h; have := (J.rings.roles (attemptAt v i)).1; have := C'.2; omega
    dsimp only
    simp only [lock]
    rw [decode_congr (Z' := far) fun j _ => ?_, decode_response J.rings (empty_subset _) C'.2 hS, scale_zero, add_zero]
    · exact le_trans (by decide +kernel) (natAbs_le_size _ 0)
    · rw [if_pos (by rfl), if_neg fun e => ?_, sub_zero]
      have := congrFun e k
      simp only [wrong, Named.bunch, Clerk.hiddenAt, if_pos k₁, if_pos (mem_sdiff.2 ⟨k₁, notMem_empty _⟩), Named.seedAt, Named.seeds, if_neg k₂, g₁, g₀, s₀, hashOf] at this
      simp at this
  obtain ⟨t, υ, zx, zm, zr, ps, keys⟩ := wanted' (C' := C') key _ a₀ (g₁ (.coinKeys n)) (g₁ (.keys n)) (g₁ (.deltas (F.R.batch n))) J.profile J.frame ft (shifts _ _ h1 h2 ht ft)
  let u₀ := streamsOf C' t υ
  have fits : (Honest.order (F := F) fun _ => d).Fits := by simp only [Order.Fits, Honest.order]; omega
  have ne : Nonempty p.Party := ⟨lead⟩
  have gd := ((programGood p F ∅ C' X J.frame J.rules).1.good (.inl (order fun _ => d)) _ (if_pos fits)).1
  obtain ⟨h₀, seeds, name, off, src⟩ := ch _ V X.profile z.η z.most (.inl (order fun _ => d)) _ d u₀ onto ok.most many ok.suffices' (if_pos fits) gd.shape.fair node
  obtain ⟨val, κ, hval, ⟨Z⟩⟩ := st _ V X.profile τ run h₀ seeds rfl ne ok.setup fit inj loss
  replace src := src val hval
  obtain ⟨s, rings, u, point, m, full⟩ := ba p F C' X V L G _ N ε key d d write lead back τ run h₀ val κ Z a₀ t υ J ht rfl lay rd bk pl name off src
  set tb := (Specified.Witness.values h₀ val P).table
  have mix : (tb.mix (table F C' fun _ => υ)).src d = u₀ := by
    show Setting.pick (G := F.setting ∅ C') (tb.src d C') _ = _
    rw [src, show u₀ C' = t from if_pos rfl]; rfl
  obtain ⟨named, Y, mv⟩ := moved valuesShown J.frame rfl sl m (by rw [mix]; exact zr)
  obtain ⟨a₁, a₂, sh, z₁, z₂⟩ := zs p F C' X write lead back key _ d d tb a₀ s ε J.profile J.rings J.frame rfl sl m (by rw [mix]; exact zx)
  obtain ⟨o, small, ho⟩ := MoulinTables.Run.Top.offset_small
  have sz := J.profile.sizes; have wd := J.profile.widths; have pn := J.profile.panels n
  have s₃ : 0 ≤ p.row.smooth₁ := by unfold Row.smooth₁; cases p.row <;> positivity
  have s₄ : 0 ≤ p.row.smooth₂ := by unfold Row.smooth₂; cases p.row <;> positivity
  have bits : p.row.n = 17 ∨ p.row.n = 18 := by cases p.row <;> simp [Row.n]
  have le (T : Finset p.Party) : #T ≤ 256 := (card_le_univ T).trans ((Fintype.card_fin _).trans_le sz.1)
  obtain ⟨l₁, l₂⟩ := lo p.row.n c (p.T₁ - p.f) (p.T₂ - p.f) bits cf (by have := le (p.wide n 0); have := pn.1 0; omega) (by have := le (p.narrow n 0); have := pn.2 0; omega)
    (by rw [← dev]; linarith [wd.2.2.1]) (by rw [← dev]; linarith [wd.2.2.2])
  obtain ⟨y, hy, y₁, y₂⟩ := ca p.row.n c _ (p.wide n) (p.narrow n) a₁ a₂ o bits small l₁ l₂
    (fun i => ⟨card_pos.1 (by have := pn.1 i; omega), z₁ i⟩) fun i => ⟨card_pos.1 (by have := pn.2 i; omega), z₂ i⟩
  choose w hw' using fun j => reads.1 _ _ (hy j)
  obtain ⟨seed⟩ : Nonempty (p.Party ↪ L.Seed) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact reads.2.2)
  choose first hf using fun j => reads.2.1 (seed j, 0)
  let a : (z : L.Ask) → z.Ans := fun | .pad .. => Classical.arbitrary _ | .part .. => 0 | .seed _ j _ => first j | .stream x => w (invFun seed x)
  let gK := keysOf g₁ u₀ a₀ n
  obtain ⟨g₂, near⟩ := Mirror.exists_near (C' := C'.1) (g := gK) (Y := Y) (nm := n) J.rings C'.2
  obtain ⟨v, -, hv⟩ := near.commit
  let pads := padsOf G a b fun e => κ e L.label
  let g' : (z : Wire.Table F.R) → z.Val := fun | .pads l => pads l | z => gK z
  let g : (z : Wire.Table F.R) → z.Val := fun | .pads (.commit m) => fun e => pads (.commit m) e - (0, 0, v e) | z => g' z
  let W := vaultOf C' u₀ key a₀ n fun _ => none
  have at₀ : W.attempts n = attemptOf C' u₀ key.2 a₀ := update_self ..
  have wide (B) : Wide ∅ C'.1 g B := wide_keys keys (wide₁ B)
  obtain ⟨-, -, -, -, desk, -⟩ := m
  let Q := ending terms n F.R C'.1 N r S key.pub msg
  have law := dn p F C' V L G N ε H a b g₀ g g' _ _ Z.host key s rings u _ W n Y first Q J.profile J.rings desk full
    (fun j hj => by
      let q := truePlan X write lead back key (fun _ => υ) d
      have fr : Fair key.2 (q.hand ((tb.mix q.known).src d)) := ⟨fun l => by
        show ((storeOf key.2 0 0 (.ring p.row.wideTop) l).map _).getD 0 = _
        rw [storeOf, if_pos rfl]; rfl, fun _ => rfl⟩
      obtain ⟨h₀, -⟩ := gives valuesOut p F C' (X.layout (order fun _ => d)) (fun _ => d) key (q.hand ((tb.mix q.known).src d)) named d d j a₀ g₁ t υ
        (fun _ => none) J.frame fr rfl sl mix
      obtain ⟨e, b⟩ := mv j hj
      have bit := b.trans (funext fun c => (congrArg (· + _) (congrFun h₀.bit c)).trans (fill_add ..).symm)
      rw [e] at bit ⊢
      rw [show (q.hand ((tb.mix q.known).src d)).t = u₀ from mix] at h₀ bit
      exact ⟨h₀.slot, h₀.key', h₀.mask, h₀.test, bit, h₀.seeds, h₀.coin⟩)
    ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, v, fun _ => (sub_add_cancel ..).symm, hv⟩ (fun _ => rfl) (fun _ => rfl)
    (fun j => by
      show ((keysOf g₁ u₀ a₀ n (.keys n) : Keys F.R) j).2.2 = _
      rw [keysOf, if_pos rfl, show L.draws (first j) = 0 from congrArg Prod.snd (hf j)]; rfl) (fun _ _ => rfl)
    (fun j ρ => by
      intro own e
      have own' : own = Named.bunch ∅ C'.1 {} s₀ n j true := bunch_keys keys j true
      have e' : (if ρ = Named.bunch ∅ C'.1 {} s₀ n j true then d₁ else d) = if own = Named.bunch ∅ C'.1 {} s₀ n j true then d₁ else d := e
      rw [if_pos own'] at e'
      exact (by_contra fun c => ne₁ (e'.symm.trans (if_neg c)) : ρ = _).trans own'.symm)
    (serving p F.R C'.1 S N r ε H g key msg _ _ terms (fi.ready u₀ n)).1
  have ys : (fun j => L.noise (a (.stream (L.short (first j)))) ((s.mine j).shares j n)) = y := funext fun j => by
    show L.noise (w (invFun seed (L.short (first j)))) _ = _
    rw [show L.short (first j) = seed j from congrArg Prod.fst (hf j), leftInverse_invFun seed.injective j, sh j, hw' j]
  rw [ys, desk, show shiftOf G b = fun _ _ => 4 from rfl] at law
  obtain ⟨e', he'⟩ := (lawWith (step G H a b g₀ Z.host N key) ((Q.via (lateOn _ _)).via (toTop G)) ((s, rings), u)).support_nonempty
  obtain ⟨e, he, ee⟩ := (PMF.mem_support_map_iff ..).1 (law ▸ (PMF.mem_support_map_iff ..).2 ⟨e', he', rfl⟩)
  obtain ⟨e₁, e₂, -⟩ : e.1 = e'.1 ∧ e.2 = e'.2.1.1.desk ∧ u = e'.2.2 := by simpa only [Prod.mk.injEq] using ee
  obtain ⟨sg, hσ, val', signed⟩ := at' p F.R C'.1 S N r ε H g key msg n W terms y (fi.ready u₀ n) len rk hr hT h2 hc wide (at₀ ▸ zm)
    (fun w => by rw [Vault.Passes]; dsimp only; rw [at₀]; exact ps) (fun i => (y₁ i).trans (congrFun ho i)) y₂ e he
  exact Z.pos _ ⟨_, mem_signing (H := H) (a := a) (b := b) (g := g₀) (r := (e'.1.2.bind (·.sig), e'.2)) hkey
    (mem_lawWith_seq.2 ⟨_, point H a b g₀, mem_lawWith_map.2 ⟨e', he', rfl⟩⟩) (e₁ ▸ hσ) val' (e₂ ▸ signed)⟩

end MoulinTables.Two.Run.Top
