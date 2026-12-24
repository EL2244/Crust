import RobustTables.Witness.Names.Tools

/-! # What the cheaters answer in a list -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent
open MoulinCores (Chal)
open Sound.Dispute (sketches)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {t : Twist X} {fixed : Set Item} {T : Shifts p} {j : p.Party} {ε : ℝ}
namespace Later
/-- The desk names zeros. -/
def Blank (W : Desk X.R) : Prop := ∀ y, W.at' y = {}
/-- The desk holds zero points alone. -/
theorem blank {s : X.State} (i : Sane C key s) (z : Zero s) : Blank s.2.1.desk := fun y => by
  rw [Desk.at']
  cases e : s.2.1.desk.named y
  exacts [rfl, z.1 _ _ (i.desk _ _ e)]
variable {W : Desk X.R}
/-- The terms under List and later requests are zero. -/
theorem padded_zero (hR : X.R.Ok ε) (sub : C ⊆ C') (z : Blank W) (hj : j ∈ C) (V s chals) {l : Label p} (hl : ∀ a, l ≠ .commit a) :
    paddedAt C C' key g W V s chals j l = padding l (g.late (.known l)) j := by
  have hi := sub hj
  have e (O) : term C' (W.setting chals) (values key V) 0 s j l O = 0 := by
    cases l with
    | commit a => exact (hl a rfl).elim
    | list l => simp only [term, Desk.setting, Points.fill_mem hR.zero.1 _ _ hi, z _]; ext <;> simp
    | step v =>
      simp only [term, Desk.setting, Points.fill_mem hR.zero.1 _ _ hi, Points.fill_mem hR.zero.2.1 _ _ hi, Points.fill_mem (hR.slots _).1 _ _ hi, Setting.masked,
        masked, Setting.coin, Setting.kit, Setting.attempt, z _]
      ext <;> simp
  have m (i) : Meets C s(j, i) := ⟨j, Sym2.mem_mk_left j i, hj⟩
  simp only [paddedAt, padding, e, zero_add, Fixed.pads, if_pos (m _)]
/-- Both seeds are zero. -/
theorem seed_zero (z : Blank W) (hj : j ∈ C') (v i c) : seedOf C' g W v i j c = 0 := by
  simp only [seedOf, Setting.kit, Desk.setting, z _, Named.accept, Named.seeds, if_pos hj]
  cases c <;> simp
/-- The chain holds zero keys. -/
theorem chain_zero (z : Blank W) (hj : j ∈ C') (v s i) : (W.setting []).chain C' v s i j = (zeros X).chain univ v 0 i j := by
  simp only [Setting.chain, Setting.coin, Setting.kit, Desk.setting, z _, zeros, Named.gateKey, Named.guardKey, Named.seeds, if_pos hj, if_pos (mem_univ j)]
/-- The point of the response is zero. -/
theorem response_zero (hR : X.R.Ok ε) (z : Blank W) (hj : j ∈ C') (chals v o i) : (W.setting chals).response C' v o i j = 0 := funext fun n => by
  simp only [Setting.response, Setting.attempt, Desk.setting, z _, response, Points.fill_mem (hR.lanes _) _ _ hj]
  simp [show (fun _ : Fin (5 * 256) => (0 : Fq)) = 0 from rfl, scale_zero]
/-- The pads toward a party under one label. -/
theorem toward_known (hj : j ∈ C) (l : Label p) (i) : toward l (g.late (.known l)) j i = spread l (l.gather j fun _ => g.pads C l s(j, i)) := by
  simp only [toward, Fixed.pads, if_pos (show Meets C s(j, i) from ⟨j, Sym2.mem_mk_left j i, hj⟩)]
/-- The pads up to one more request. -/
theorem pairPads_more {v : View p} {toss : Toss} (ht : v.steps ≠ [] → v.toss = toss) (x : List Fp × ℕ) (i) : let v' : View p := ⟨v.list, toss, v.steps ++ [x]⟩
    g.pairPads C j v' i = g.pairPads C j v i + spread (.step v') ((Label.step v').gather j fun _ => g.pads C (.step v') s(j, i)) := by
  intro v'
  have e : v' = Book.next ⟨v, [], 0⟩ toss x.1 x.2 := by
    show (⟨_, _, _⟩ : View p) = ⟨_, if v.steps = [] then toss else v.toss, _⟩
    split_ifs with h
    exacts [rfl, by rw [ht h]]
  have tr : trail v' = trail v ++ [.step v'] := by rw [e]; exact After.trail_next ⟨v, [], 0⟩ toss x.1 x.2
  rw [Fixed.pairPads, tr, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; rfl

attribute [local irreducible] Holds in
/-- Pick gives the challenge of the honest signers. -/
theorem holds_picks {V : Vault p} {l : Listing p} {toss : Toss} {n : ℕ} {more : List Chal} (hT : ∀ z y, V.shifts z = some y → T z = some y) (short : more.length ≤ 16)
    (pk : ∀ k < more.length, PickAt key g V l toss (n + k) (more.getD k 0)) : Holds (Sees C g fixed T) (· = more) (picks key.pub l toss n more.length) := by
  rw [picks, min_eq_left short]
  refine Holds.map ((holds_mapM (v := fun i => some (more.getD (i - n) 0)) fun i hi => ?_).mono fun r e => ?_)
  · obtain ⟨lo, hi⟩ := List.mem_range'_1.1 hi
    obtain ⟨x, y, r, hx, hy, hr, hc⟩ := pk (i - n) (by omega)
    rw [show n + (i - n) = i by omega] at hx hy
    have ex : position { list := l } i = x := Sound.Release.position_eq (v := { list := l }) hx
    simp only [ex]
    refine (peek_sees (.plus toss l i)).bind fun (y' : Plus) e => ?_
    obtain rfl : y' = y := e y (hT _ _ hy)
    refine Holds.bind (P := (· = take 64 (g.hash (take 64 (g.hash key.pub.pk.encode) ++ l.msg))))
      ((hashes_sees _).bind fun _ e => (hashes_sees _).bind fun _ e' => Holds.pure (by rw [e', e])) ?_
    rintro _ rfl
    refine Holds.map ((Signs.holds_each (v := chalAt g.hash key l x y') fun k => Holds.map
      ((hashes_sees _).bind fun _ e => (hashes_sees _).bind fun _ e' => Holds.pure ?_)).mono fun c e => ?_)
    · simp only [e', e, chalAt, hashAt, MoulinCores.commitment, Key.pub]
    · rw [e, firstAdmitted_eq, hr, hc]; rfl
  · rw [e, List.filterMap_map]
    refine (List.filterMap_eq_map' (f := fun i => more.getD (i - n) 0) ▸ rfl : _ = (List.range' n more.length).map fun i => more.getD (i - n) 0).trans ?_
    exact List.ext_getElem (by simp) fun k h₁ h₂ => by simp [List.getD_eq_getElem?_getD, h₂]
variable {v : View p} (fx : ∀ y ∈ .coin v.list.coin :: v.list.items, y ∈ fixed)
include fx
/-- The tags under zero keys. -/
theorem holds_tags : Holds (Sees C g fixed T) (fun u : Tags =>
    (sent v < done v → u.1 = g.tag v (.ofNat 16 (sent v)) j (.chain ((zeros X).chain univ v 0 (.ofNat 16 (sent v)) j))) ∧
      ∀ i : Fin 16, Released v i → ∀ b, u.2 i b = g.tag v i j (.seed b 0)) (tags univ (fun v i k => peek (.late (.tag v i j k))) (zeros X) 0 j (.step v)) := by
  have last (c : Tag) : Holds (Sees C g fixed T) (fun u : Tags => u.1 = c ∧ ∀ i : Fin 16, Released v i → ∀ b, u.2 i b = g.tag v i j (.seed b 0)) (do
      let y : Fin 16 → Bool → Tag ← each 16 fun i => if Released v i then do
          let t₀ : Tag ← peek (.late (.tag v i j (.seed false (((zeros X).kit v i).seeds univ ((0 : Secrets X.R).2 i) j).1)))
          let t₁ : Tag ← peek (.late (.tag v i j (.seed true (((zeros X).kit v i).accept univ ((0 : Secrets X.R).2 i) j))))
          pure fun b => if b then t₁ else t₀
        else pure 0
      pure (c, y) : Code X Tags) := by
    refine (holds_each' (P := fun (i : Fin 16) (y : Bool → Tag) => Released v i → ∀ b, y b = g.tag v i j (.seed b 0)) fun i => ?_).bind fun y h => ⟨rfl, h⟩
    split
    · refine (peek_sees (.late (.tag ..))).bind fun t₀ e₀ => (peek_sees (.late (.tag ..))).bind fun t₁ e₁ _ b => ?_
      have e₀ := e₀ fx; have e₁ := e₁ fx
      simp only [Named.accept, Named.seeds, if_pos (mem_univ j), Setting.kit, zeros, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero] at e₀ e₁
      cases b
      exacts [e₀, e₁]
    · next m => exact fun m' => (m m').elim
  unfold tags
  dsimp only
  split
  · exact (peek_sees (.late (.tag ..))).bind fun c e => (last c).mono fun u h => ⟨fun _ => h.1.trans (e fx), h.2⟩
  · next m => exact (last 0).mono fun u h => ⟨fun m' => (m m').elim, h.2⟩
/-- The message is that of honest code, with the twist. -/
theorem holds_message (hR : X.R.Ok ε) (sub : C ⊆ C') (z : Blank W) (hj : j ∈ C) (V chals) : Holds (Sees C g fixed T)
    (fun y => ∃ m, y = twisted t v.list.signers j m ∧ Stepped C C' key g W V v chals j m) (message t v (g.late (.known (.step v))) j) := by
  have hi := sub hj
  refine (holds_each' (P := fun (i : Fin 16) (y : (p.Party → X.R.K) × Vec 5 Fq) => Released v i → y = g.stream (.body v i j ((zeros X).chain univ v 0 i j))) fun i => ?_).bind
    fun b hb => (holds_each' (P := fun (i : Fin 16) (y : Vec 5 Fq) => Released v i → y = g.stream (.lock v i j 0)) fun i => ?_).bind fun lock hl =>
      (holds_tags fx).bind fun u hu => Holds.pure ?_
  · split
    · exact (peek_sees (.hash (.body ..))).mono fun _ e _ => e
    · next m => exact fun m' => (m m').elim
  · split
    · exact (peek_sees (.hash (.lock ..))).mono fun _ e _ => e
    · next m => exact fun m' => (m m').elim
  have pd := padded_zero (key := key) (g := g) hR sub z hj V (g.secrets v.list) chals (l := .step v) nofun
  let m : Terms X.R := padding (.step v) (g.late (.known (.step v))) j
  refine ⟨(((m.1, m.2.1, m.2.2.1, fun i l => m.2.2.2 i l + (b i).1 l), fun i => lock i + (b i).2), u), rfl, ?_, fun i rel => ?_, fun lt => ?_⟩
  · rw [pd]; exact ⟨rfl, rfl, rfl⟩
  · rw [pd, chain_zero z hi, ← hb i rel, response_zero hR z hi, seed_zero z hi, ← hl i rel, zero_add]
    exact ⟨fun _ _ => rfl, rfl, fun c => by rw [seed_zero z hi]; exact hu.2 i rel c⟩
  · intro i
    rw [chain_zero z hi]; exact hu.1 lt
end Later
open Later

/-- Both seeds of a holder whose points are named are zero. -/
theorem trueSeeds : TrueSeeds := fun _ _ _ _ _ _ _ _ _ _ _ i z _ hj v n c => seed_zero (blank i z) hj v n c

/-- The answer to List is that of honest code. -/
theorem saysList : SaysList := by
  intro p X C C' Q ε key g t fine u u' S l a set z h
  have bl := blank (set.runs Sound.keeps Sound.keepsNet fine h).1.sane z
  obtain ⟨c, s, r, -, h2, e, e', -⟩ := runs_says h
  have k := tell_holds h2 drawn_none (fun y => y = (fun j => some (padding (.list l) (g.late (.known (.list l))) j),
      (⟨{ list := l }, [], toward (.list l) (g.late (.known (.list l)))⟩ : Memory X)))
    (Holds.map ((peek_sees (.late (.known (.list l)))).mono fun π hπ => by rw [show π = _ from hπ]))
  rw [e', (Prod.mk.inj k).2]
  refine ⟨⟨rfl, rfl, fun j hj => funext fun i => (toward_known (g := g) hj (.list l) i).trans ?_⟩, fun j hj => ?_⟩
  · rw [Fixed.pairPads, After.trail_base, List.map_singleton, List.sum_singleton]
  · rw [e j hj, (Prod.mk.inj k).1, padded_zero fine.ok.rings fine.sub bl hj _ _ _ (l := .list l) nofun]

/-- The answer to a later request is that of honest code, with the twist. -/
theorem saysStep : SaysStep := by
  intro p X C C' Q ε key g t fine u u' S v chals more toss D a set z fx ⟨m₁, m₂, m₃⟩ ht len pk h v'
  have bl := blank (set.runs Sound.keeps Sound.keepsNet fine h).1.sane z
  obtain ⟨c, s, r, h1, h2, e, e', -⟩ := runs_says h
  have l := (Sane.plays Sound.keeps fine h1 set.sane).2
  have d : Drawn u.2.2.2.shifts s := fun x y hx => ⟨by rw [l.key _ set.key]; nofun, l.shifts x y hx⟩
  have k := tell_holds h2 d (fun y => Recalls C g v' (chals ++ more) y.2 ∧ ∀ j ∈ C, ∃ x, y.1 j = some x ∧
      ∃ m, x = twisted t v.list.signers j m ∧ Stepped C C' key g u'.2.2.1.desk u'.2.2.2 v' (chals ++ more) j m) (by
    show Holds _ _ (answer C key.pub t (.step v.list.coin toss D more.length) u.1.own)
    generalize u.1.own = M at m₁ m₂ m₃
    obtain ⟨v₀, c₀, π₀⟩ := M
    obtain rfl : v = v₀ := m₁.symm
    obtain rfl : chals = c₀ := m₂.symm
    refine (peek_sees (.late (.known (.step v')))).bind fun π hπ => (holds_picks (fun _ _ => id) (by omega) pk).bind fun c hc => ?_
    obtain rfl : π = g.late (.known (.step v')) := hπ
    refine (holds_each_cheater fun j hj => holds_message (v := v') fx fine.ok.rings fine.sub bl hj u'.2.2.2 (chals ++ more)).bind fun a ha =>
      Holds.pure ⟨⟨rfl, by rw [hc], fun j hj => funext fun i => ?_⟩, ha⟩
    show π₀ j i + toward (.step v') _ j i = _
    rw [show π₀ j = _ from m₃ j hj, toward_known hj, pairPads_more ht])
  refine ⟨e' ▸ k.1, fun j hj => ?_⟩
  obtain ⟨x, hx, m, rfl, st⟩ := k.2 j hj
  exact ⟨m, (e j hj).trans hx, st⟩

/-- The sketches are those of honest code, with the twist, and both ends sign. -/
theorem saysDispute : SaysDispute := by
  intro p X C C' Q ε key g t fine u u' S d
  refine ⟨fun ch a fx ⟨m₁, m₂, m₃⟩ h j hj => ?_, fun ψ other a h j hj => ?_⟩
  · obtain ⟨c, s, r, -, h2, e, -⟩ := runs_says h
    refine (e j hj).trans (tell_holds h2 drawn_none
      (fun y => y.1 j = some fun l => if l ∈ d.view.list.signers.erase j then sketches C g d j l + t.sketch else 0) ?_)
    show Holds _ _ (answer C key.pub t (.dispute d.view.list.coin d.height d.dl ch) u.1.own)
    generalize u.1.own = M at m₁ m₂ m₃
    obtain ⟨v₀, c₀, π₀⟩ := M
    obtain rfl : d.view = v₀ := m₁.symm
    obtain rfl : d.chals = c₀ := m₂.symm
    refine (peek_sees (.late (.weights d))).bind fun ω hω => (peek_sees (.masks d)).bind fun ρ hρ => Holds.pure (congrArg some (funext fun l => ?_))
    refine if_ctx_congr Iff.rfl (fun m => ?_) fun _ => rfl
    rw [sketches, if_pos m, ← m₃ j hj, hω fx, show ρ = _ from hρ]
    exact congrArg (fun x => sketch d _ _ x + t.sketch) (if_pos ⟨j, Sym2.mem_mk_left j l, hj⟩)
  · obtain ⟨c, s, r, -, h2, e, -⟩ := runs_says h
    exact (e j hj).trans (tell_holds h2 drawn_none (fun y => y.1 j = some ()) rfl)

end RobustTables.Witness.Names
