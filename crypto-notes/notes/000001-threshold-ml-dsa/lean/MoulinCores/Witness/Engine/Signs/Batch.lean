import MoulinCores.Witness.Engine.Signs.BatchHost
import MoulinCores.Witness.Engine.Signs.BatchFacts
import MoulinCores.Witness.Engine.Signs.Posts
import MoulinCores.Proof.Engine.Rules

/-! # One batch on the engine as specified -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Specified.Witness (typed values parties' answers Wraps)
open SeedEngine.Keyed.Proof (dressed mix_self)
open SeedEngine.Proof.Honest (put_self put_ne)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {X : F.Rules ∅ C'} {c : p.Crew} {B : Type} {RB : B → Type} {chance pre run}
  {write : ℕ → (F.setting ∅ C').Msg → F.Str} {wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V}
  {h : (z : K.hash.Raw) → K.hash.Ans z} {val : K.streams.short.Streams} (Z : Hosted K X chance (pre : Prog B RB Unit) run h val)
  {ps : (z : K.Post B) → Prog (K.Port B) (Port.Ans RB) (z.port.Ans RB)} {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {key : Key} {s : F.Home ∅ C'} {x : (F.setting ∅ C').Real} {st : (F.setting ∅ C').Store} {k : Program} {n m : ℕ}
  {g rid : F.Dg} {a : F.Sources × F.Values} {a₀ : F.Index} {y₀ : p.Party → Pair} {all : Bool} {M : (F.setting ∅ C').Matching}

theorem Hosted.keeps {P : (F.setting ∅ C').Program} (hP : P.Shape X.profile) (hx : SeedEngine.Keyed.Proof.Inv X.profile x ∧ x.known.isSome) {z r}
    (hr : r ∈ (parties' X.profile K.intake h val Z.beside z x).support) : SeedEngine.Keyed.Proof.Inv X.profile r.2 ∧ r.2.known.isSome :=
  let ⟨_, a, e⟩ := (Z.acting hP).keep z x ⟨x, hx, rfl⟩ r hr; e ▸ a
theorem part_draws (sh : (prog X c k g).Shape X.profile) (w : Waiting X c key st n s x) :
    Meet all (lawWith (stepWith ν N H T (portsWith K ps) Z.host key) (draws K c g) (s, Z.at' x)) fun r =>
      ∃ b x', r.2 = ({ s with salts := b }, Z.at' x') ∧ Drawn X c st n r.1 b x' := by
  refine (Meet.foldlM (Inv := fun l t r => ∃ b x', r = ({ s with salts := b }, Z.at' x') ∧ Sound X st x' ∧
      ∀ j ∈ F.preparers c, if j ∈ l then b j = n + 1 ∧ x'.count j = n + 1 ∧ x'.salt j = some (t j) ∧ x'.stood j = st else b j = n ∧ x'.count j = n)
    (F.preparers c).toList [] (fun l j rest t r e ⟨b, x', hr, sd, i⟩ => ?_)
    ⟨s.salts, x, rfl, w.sound, fun j hj => by simpa using w.counts j hj⟩).mono fun r _ ⟨b, x', hr, sd, i⟩ =>
      ⟨b, x', hr, sd, fun j hj => by simpa [hj] using i j hj⟩
  obtain ⟨hj, hl, -⟩ := split_toList e
  subst hr
  refine .fmap (.call ?_)
  rw [stepWith_draw j (by simp [w.keyed.1]), show lawWith Z.host ((portsWith K ps).draw j) (Z.at' x') = _ from Z.acts (.draw j) x' sd.1]
  refine .map (.map (.of_all fun y hy => ?_))
  have kp := Z.keeps sh sd.1 hy
  simp only [parties', Specified.salted, if_pos (show j ∉ (F.setting ∅ C').corrupt ∧ x'.known.isSome from ⟨notMem_empty _, sd.1.2⟩)] at hy
  obtain ⟨f, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  refine ⟨_, _, rfl, ⟨kp, sd.2⟩, fun l' hl' => ?_⟩
  have := i l' hl'; have := i j hj; have := sd.2
  by_cases z : l' = j
  · subst z; simp_all
  · simp_all [update_of_ne z]

theorem part_starts (J : Joined X m) (sh : (prog X c k g).Shape X.profile) (most : 0 < F.most)
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (sk : Stock key st) (sv : Serves K X c k g rid a h val)
    (rd : ∀ P r y, X.read P r (write r y) = some y) (bk : ReadsBack X c write lead back) (w : Waiting X c key st n s x) (rm : Room c k n g rid N s)
    (drawn : k = .attempts → ∀ j ∈ p.signers c, y₀ j ∈ (ν (s.share j (p.signers c) ((s.batch g).getD n, 0))).support) {salt b x₁}
    (d : Drawn X c st n salt b x₁) : Meet false (lawWith (stepWith ν N H T (portsWith K ps) Z.host key) (starts K c k g salt) ({ s with salts := b }, Z.at' x₁))
      fun r => ∃ w x', r.2.2 = Z.at' x' ∧ Started X c write lead back st k n g rid (values h val (prog X c k g)).table salt w r.1 x' ∧
        JoinedOn key (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) y₀ { s with salts := b } (F.preparers c).toList r.2.1 w := by
  have roles := J.frame.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have ne' : (F.preparers c).toList ≠ [] := by simpa using (ne.mono roles.1).ne_empty
  set tb := (values h val (prog X c k g)).table with htb
  let I (l : List p.Party) (t : F.Dg × (p.Party → p.Party → F.Mac)) (u : Z.σ) (w : p.Party → F.Index → Vec 6 Fq) : Prop :=
    ∃ x', u = Z.at' x' ∧ Sound X st x' ∧ x'.count = x₁.count ∧ x'.stood = x₁.stood ∧ (∀ j ∉ l, x'.salt j = x₁.salt j) ∧ (l ≠ [] → t.1 = rid) ∧
      ∀ j ∈ l, x'.runs j (n + 1) = .joining ((planOn X c write lead back st k g tb w).live salt j ⟨rid, []⟩) ∧ ∀ v ∈ F.preparers c, v ≠ j → t.2 j v = tb.join rid j v
  refine (startsWith (s := { s with salts := b }) (E := portsWith K ps) (h := Z.host) (g₁ := g) (salt := salt) most y₀ w.keyed.1 w.sizes rm.new
    (fun j => w.idle j n le_rfl) rm.room rm.free (fun j hj => (d.2 j hj).1) drawn (fun t j y => (y.1, update t.2 j y.2)) (g, 0) I
    ⟨x₁, rfl, d.1, rfl, rfl, fun _ _ => rfl, fun z => (z rfl).elim, nofun⟩ fun l j t u w hj hl ⟨x', hu, sd, cn, so, sa, _, ru⟩ => ?_).mono
    fun r _ ⟨w, ⟨x', hu, sd, cn, _, _, nm, ru⟩, jn⟩ => ⟨w, x', hu, ⟨sd, nm ne', fun j hj => ⟨cn ▸ (d.2 j hj).2.1, ru j (mem_toList.2 hj)⟩⟩, jn⟩
  subst hu
  have pa : X.profile.parse (.inl (order c k g salt)) = some ⟨prog X c k g, salt, (planOn X c write lead back st k g tb 0).source⟩ :=
    (if_pos most).trans (by rw [lay]; rfl)
  have law (w') := start_law (I := K.intake) (g := h) (val := val) (z := Z.beside) (priv := w') (s := x') pa ⟨hj, (sa j hl).trans (d.2 j hj).2.2.1, trivial, by
      rw [so, (d.2 j hj).2.2.2]; exact (fits_on (tb := tb) (w := 0) most lay rd bk sk).needs,
    fun k x a z => (nomatch (reads_none _ _ k x).symm.trans z), fun k x _ z => by erw [reads_none] at z; cases z⟩ (reads_none _ _)
  simp only [sv.name, cn, (d.2 j hj).2.1, sd.2] at law
  refine ⟨_, fun w' => Z.at' _, fun w' => ⟨(Z.acts (.start j (.inl (order c k g salt)) w') x' sd.1).trans ((congrArg _ (law w')).trans (PMF.pure_map ..)),
    _, rfl, ⟨Z.keeps sh sd.1 ((PMF.mem_support_pure_iff ..).2 rfl |> (law w').symm.subst (motive := fun l => _ ∈ PMF.support l)), rfl⟩, rfl, so,
    fun i hi => ?_, fun _ => rfl, fun i hi => ?_⟩⟩
  · simp only [List.mem_append, List.mem_singleton, not_or] at hi
    exact (update_of_ne hi.2 ..).trans (sa i hi.1)
  · by_cases z : i = j
    · subst z
      dsimp only
      refine ⟨(put_self ..).trans ?_, fun v hv ne => (congrFun (update_self ..) v).trans (if_pos ⟨hv, ne⟩)⟩
      simp only [Plan.live, planOn, Run.Honest.plan, update_self]; rfl
    · obtain ⟨r₁, r₂⟩ := ru i (by simpa [z] using hi)
      dsimp only
      refine ⟨(congrFun (put_ne _ z ..) _).trans (r₁.trans ?_), fun v hv ne => (congrFun (update_of_ne z ..) v).trans (r₂ v hv ne)⟩
      simp only [Plan.live, planOn, Run.Honest.plan, update_of_ne z]

theorem part_sends (po : Posts) (hp : Passing K ps) (J : Joined X m) (gd : (prog X c k g).Good M X.profile) (ha : a₀.val = 0)
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (sk : Stock key st) (sv : Serves K X c k g rid a h val)
    (sg : Strings K X write wrap) (bk : ReadsBack X c write lead back) {salt w t}
    (nv : k = .attempts → ∀ j ∈ p.signers c, ¬ Order.Void (bareOn X c write lead back st g (values h val (prog X c k g)).table rid a₀ j + w j a₀))
    (d : Started X c write lead back st k n g rid (values h val (prog X c k g)).table salt w t x) :
    Meet all (lawWith (stepWith ν N H T (portsWith K ps) Z.host key) (sends K X c write wrap lead back k n g t) (s, Z.at' x)) fun r =>
      ∃ x' z res, r.2 = (s, Z.at' x') ∧ r.1.1 = rid ∧ Ran X c key k g rid a a₀ w r.1.2 z res ∧ Passed X c st k n g rid res x' := by
  have most : 0 < F.most := ha ▸ a₀.2
  have roles := J.frame.roles c
  set tb := (values h val (prog X c k g)).table with htb
  let q := planOn X c write lead back st k g tb w
  obtain ⟨t, mac⟩ := t
  obtain rfl : t = rid := d.2.1
  have mx : tb.mix q.known = tb := mix_self tb
  have sr : (tb.mix q.known).src t = picked C' a := by rw [mx]; exact funext sv.src
  have ga : (plan X c k g 0 (blankTable F C') 0 write lead (back k)).gather = q.gather := gather_congr rfl rfl rfl
  refine .of_all fun r hr => ?_
  rw [sends, ga] at hr
  obtain ⟨r', hr', rfl⟩ := Z.posting hp gd.shape (post_calls ..) d.1.1 r hr
  obtain ⟨⟨x', ix, ex⟩, sm, ⟨dr, vd⟩, v, ev, pa, ru⟩ := po _ X.profile K.intake M q (wrap q.prog) tb salt (typed h) _ _ _ _ x (n + 1) () t mac
    (fun l d e => d = t ∧ (k = .attempts → (order (F := F) c k g fun _ => g).sends ≤ l → ∀ j ∈ p.signers c, e (.void a₀ j) = (0 : Circuits.Bit)))
    rfl J.setting gd (fits_on most lay sg.1 bk sk) (fun j r m _ _ _ _ => sg.2 q.prog j r m) (Z.acting gd.shape) ⟨x, d.1.1, rfl⟩ rfl (fun _ _ _ _ => rfl)
    (fun e => by rw [sr]; exact unrefused J.frame sk gd e) (fun r d e _ z => by rw [z.1]; exact sv.off _ e)
    (fun v e o z _ ev ho ⟨z₁, z₂⟩ => ⟨(sv.chain ..).trans z₁, fun hk l j hj => by
      subst hk
      have has : (order (F := F) c .attempts g fun _ => g).Has .attempts a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
      have r2 : q.prog.round (.void a₀ j) = (order (F := F) c .attempts g fun _ => g).sends := round_uses (x := .void a₀ j) ⟨has, hj⟩
      by_cases l₁ : v.len + 1 = (order (F := F) c .attempts g fun _ => g).sends
      · exact (if_pos (by rw [r2, l₁])).trans (void_on gd.shape ha hj (roles.1 hj) l₁ (z₁.trans ev.symm) ho (ev ▸ nv rfl j hj))
      · exact (if_neg (by rw [r2]; omega)).trans (z₂ rfl (by omega) j hj)⟩)
    ⟨rfl, fun _ l => absurd l (Nat.not_succ_le_zero _)⟩ (fun j hj v hv z => by rw [mx]; exact (d.2.2 j hj).2.2 v hv z) (fun j hj => (d.2.2 j hj).2.1) r' hr'
  obtain ⟨fo, eq, g', y, sh, ou⟩ := pa
  rw [sr] at fo eq sh ou
  rw [← eq, hand_on sk] at sh ou
  have le : (prog X c k g).depth ≤ q.prog.span := Nat.le_add_right ..
  refine ⟨r'.2, fun κ o => if (q.prog.out κ o).isSome then y κ o else 0, _, rfl, dr,
    ⟨true_on J.frame sk gd le fo, fun hk => ?_, fun x S φ u z => (facts_on sk fo x (gd.shape.places x).2).2.2 ⟨S, φ, u, z⟩, fun j hj => ⟨((ru j hj).2.1).trans dr, ?_, ?_, fun za => ?_⟩⟩,
    ⟨ex ▸ ix, sm.2.2.1.trans d.1.2⟩, fun j hj => ⟨(congrFun sm.2.2.2 j).trans (d.2.2 j hj).1, (ru j hj).1, (ru j hj).2.2⟩⟩
  · subst hk
    have has : (order (F := F) c .attempts g fun _ => g).Has .attempts a₀ := ⟨rfl, by simp [Honest.order, ha]⟩
    refine ⟨termed_on sk ha gd le fo, fun j hj => (view_of (fun ⟨_, _, _, l⟩ => nomatch (role_void ⟨has, hj⟩).symm.trans l) _).trans
      (vd rfl (le_trans (Depth.sends _ rfl) (Proof.Honest.depth_le_last q.prog)) j hj)⟩
  · exact congrArg (·.shown) (Option.some.inj (ou j ⟨hj, notMem_empty _⟩))
  · intro κ o sl hsl
    refine (congrArg (fun r : (F.setting ∅ C').Result => ((r.held κ o).map (·.point)).getD 0) (Option.some.inj (ou j ⟨hj, notMem_empty _⟩))).trans ?_
    dsimp only
    cases z : q.prog.out κ o with
    | none => erw [z]; simp [z, Points.fill]
    | some u =>
      have := (Proof.fills _ _ (F.kind κ).pts _ ((F.kind κ).isSlot u.wire.slot) C'.1 _ (y κ o)).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh κ o u z) j trivial
      erw [z]
      simp only [z, ← hsl u z, Option.map_some, Option.getD_some, Option.isSome_some, if_true]
      exact this
  · rintro ⟨i, u⟩
    have ht : (Live.world { q.live salt j v with got := Proof.Honest.gotOf q r'.1.2 j } (tb.mix q.known)).toHand.t = picked C' a :=
      (congrArg (tb.mix q.known).src ev).trans sr
    have pt (κ o) (L : (F.setting ∅ C').Live) (t) : (((L.result t j).held κ o).map (·.point)).getD 0 = ((L.req.prog.out κ o).map fun u =>
        L.req.prog.wire u.wire (some j) (L.world t).toHand (L.req.prog.replies L.view.seen)).getD 0 := by
      simp only [Live.result, Option.map_map]; rfl
    by_cases z : (order (F := F) c k g fun _ => g).Tags i u
    · have o₁ : q.prog.out .low (i, u) = _ := if_pos z
      have o₂ : q.prog.out .high (i, u) = _ := if_pos z
      exact ⟨(pt ..).trans (by erw [o₁]; exact mask_zero (κ := .low) za _ _ j (· (.tagLow i u)) rfl _ ht _),
        (pt ..).trans (by erw [o₂]; exact mask_zero (κ := .high) za _ _ j (· (.tagTop i u)) rfl _ ht _)⟩
    · have o₁ : q.prog.out .low (i, u) = _ := if_neg z
      have o₂ : q.prog.out .high (i, u) = _ := if_neg z
      exact ⟨(pt ..).trans (by erw [o₁]; rfl), (pt ..).trans (by erw [o₂]; rfl)⟩

theorem part_takes (J : Joined X m) (ha : a₀.val = 0) (h₀ : Waiting X c key st n s x) (rm : Room c k n g rid N s) {salt b w s₂ x₃ out z res}
    (hb : ∀ j ∈ F.preparers c, b j = n + 1)
    (jn : JoinedOn key (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) y₀ { s with salts := b } (F.preparers c).toList s₂ w)
    (ran : Ran X c key k g rid a a₀ w out z res) (pd : Passed X c st k n g rid res x₃) :
    Meet all (lawWith (stepWith ν N H T (portsWith K ps) Z.host key) (takes K c n) (s₂, Z.at' x₃)) fun r =>
      r.2.2 = Z.at' x₃ ∧ Shut X c key st k n g rid a a₀ y₀ s (rid, out) r.2.1 x₃ := by
  obtain ⟨B₁, os, ru', no, hs, same, lst, lo, run⟩ := jn
  have roles := J.frame.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  obtain ⟨j₀, hj₀⟩ := id ne
  rw [if_pos ⟨j₀, mem_toList.2 (roles.1 hj₀), hj₀⟩] at lst
  subst hs
  have lo' (j) (hj : j ∈ p.signers c) := (lo j).trans (if_pos ⟨mem_toList.2 (roles.1 hj), hj⟩)
  simp only [takes, act]
  rw [collects_eq]
  refine (collectsOn (s := { ({ s with salts := b } : F.Home ∅ C') with
      toFront := { ({ s with salts := b } : F.Home ∅ C').book B₁ with orders := os, runs := ru' }, noise := no }) (n := n)
      (r := reqOf F c k ((s.batch g).getD n)) (g := rid) (out := res) (by simp [Front.book, lst.2.1, ← h₀.sizes.2]) rm.fresh rfl
    (fun j hj => ⟨(run j (mem_toList.2 (roles.1 hj)) hj).1, (congrArg (·.status n) (lo' j hj)).trans (by simp [loc, Book.setStatus]),
      (Z.acts (.result j (n + 1)) x₃ pd.1.1).trans ((PMF.pure_map (fun r : _ × (F.setting ∅ C').Real => (r.1, Z.at' r.2)) ((x₃.runs j (n + 1)).result, x₃)).trans
        (by rw [(pd.2 j (roles.1 hj)).2.1]; rfl)), (ran.results j (roles.1 hj)).1⟩) ne).mono fun y _ ⟨B', rs, hx, same', ro, lo₂, rs'⟩ => ?_
  rw [hx]
  refine ⟨rfl, ⟨⟨same'.1.trans (same.1.trans h₀.keyed.1), h₀.keyed.2⟩, ⟨by simp [Front.book, lst.1, h₀.sizes.1], ?_⟩,
      fun j hj => ⟨hb j hj, (pd.2 j hj).1⟩, fun j m hm => ?_,
      ⟨same'.2.1.trans (same.2.1.trans h₀.still.1), same'.2.2.1.trans (same.2.2.1.trans h₀.still.2.1),
        same'.2.2.2.1.trans (same.2.2.2.trans h₀.still.2.2.1), h₀.still.2.2.2⟩, pd.1⟩,
    ⟨same'.2.2.2.2.1.trans lst.2.1, same'.2.2.2.2.2.trans lst.2.2, ro, fun j hj => ((lo₂ j).trans (if_pos hj)).trans (loc_pass_congr (lo' j hj) n _)⟩,
    ⟨fun j m hm => (rs' j m).trans (if_neg fun z => hm z.2), rfl, rfl, salt, lst.1⟩,
    ⟨w, z, res, ran, pd, fun j hj => ⟨(rs' j n).trans (if_pos ⟨hj, rfl⟩), fun hk => (run j (mem_toList.2 (roles.1 hj)) hj).2 hk a₀ ha⟩⟩⟩
  · exact (congrArg List.length (same'.2.2.2.2.1.trans lst.2.1)).trans (by simp [h₀.sizes.2])
  · refine (congrArg (·.status m) (lo₂ j)).trans ?_
    have ne : m ≠ n := by omega
    have := h₀.idle j m (by omega)
    split_ifs with hj
    · refine (congrArg (·.status m) (loc_pass_congr (lo' j hj) n _)).trans ?_
      simpa [loc, Book.pass, Book.setStatus, Book.mark, ne] using this
    · exact (congrArg (·.status m) ((lo j).trans (if_neg fun z => hj z.2))).trans this

theorem parts_of (good : ProgramsGood) (po : Posts) : Parts := by
  intro p F C' K X c B RB write wrap lead back chance pre run h val Z ps ν N H T key st k n g rid a a₀ m hp J ha lay sg bk sk sv step tb
  have most : 0 < F.most := ha ▸ a₀.2
  have gd : (prog X c k g).Good (X.matching _) X.profile :=
    ((good p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1.good (.inl (order c k g fun _ => g)) _ (if_pos most)).1
  refine ⟨bareOn X c write lead back st g tb rid a₀, fun s x w rm => ⟨fun _ => part_draws Z gd.shape w, fun y₀ hy => ?_⟩⟩
  have two := fun salt b x₁ => part_starts Z (salt := salt) (b := b) (x₁ := x₁) (ps := ps) (H := H) (T := T) J gd.shape most lay sk sv sg.1 bk w rm fun e j hj => (hy e j hj).1
  have three (all salt w t s₂ x₂) (d : Started X c write lead back st k n g rid tb salt w t x₂) (e : k = .attempts → ∀ j ∈ p.signers c, w j a₀ = image key.1.2 (y₀ j)) :=
    part_sends Z (all := all) (s := s₂) (ν := ν) (N := N) (H := H) (T := T) po hp J gd ha lay sk sv sg bk (fun hk j hj => e hk j hj ▸ (hy hk j hj).2) d
  refine ⟨two, three, fun all salt b w' s₂ x₃ out z res hb jn ran pd => part_takes Z J ha w rm hb jn ran pd, ?_⟩
  refine (part_draws Z gd.shape w).seq fun ⟨salt, _⟩ ⟨b, x₁, e, d⟩ => ?_
  subst e
  refine (two salt b x₁ d).seq fun ⟨t, s₂, _⟩ ⟨w', x₂, e, sd, jn⟩ => ?_
  subst e
  refine (three false salt w' t s₂ x₂ sd fun hk j hj => ?_).seq fun ⟨⟨d', out⟩, _⟩ ⟨x₃, z, res, e, e', ran, pd⟩ => ?_
  · obtain ⟨_, _, _, _, -, -, -, -, run⟩ := jn
    exact ((run j (mem_toList.2 ((J.frame.roles c).1 hj)) hj).2 hk a₀ ha).1
  subst e e'
  exact (part_takes Z J ha w rm (fun j hj => (d.2 j hj).1) jn ran pd).seq fun r e => .ret ⟨x₃, e⟩
theorem parts : Parts := parts_of programsGood posts

end MoulinCores.Run.Signs
