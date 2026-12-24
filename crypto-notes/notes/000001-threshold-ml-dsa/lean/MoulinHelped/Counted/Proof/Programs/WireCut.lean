import MoulinHelped.Counted.Proof.Programs.WireLink
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' β π : ℕ} {l : Link G} {x : Cut G}

abbrev piece : _root_.Cost.Rep Bytes := sized (2 ^ 28)
abbrev csRep : _root_.Cost.Rep (List ((Field G × Option (Party G)) × Bytes)) := many (_root_.Cost.both (_root_.Cost.both field (maybe cnt)) piece) 260
abbrev psRep : _root_.Cost.Rep (List ((Field G × Party G) × Bytes)) := many (_root_.Cost.both (_root_.Cost.both field cnt) piece) 512
def cutRep : _root_.Cost.Rep (Cut G) := fun x => _root_.Cost.both csRep psRep (x.cs, x.ps)
instance [h : Ev E v x cutRep c m] : Ev E v x.cs csRep (.comp .fst c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
instance [h : Ev E v x cutRep c m] : Ev E v x.ps psRep (.comp .snd c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
instance {p q} [h : Want E v (p, q) (_root_.Cost.both csRep psRep) c m] : Ev E v (⟨p, q⟩ : Cut G) cutRep c m := h.out.as fun _ => id
def csOf (l : Link G) := l.fields.flatMap fun f => (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map fun y => (f, y)
def psOf (l : Link G) := l.fields.flatMap fun f => (f.sources l.task l.party).map fun y => (f, y)
theorem cut_eq (p q : Bytes) : l.cut p q = (cutBy ((csOf l).map fun y => y.2.2) p).bind fun A =>
    (cutBy ((psOf l).map fun y => y.1.pieceAt l.task y.2) q).bind fun B => some ⟨((csOf l).map fun y => (y.1, y.2.1)).zip A, (psOf l).zip B⟩ := rfl
def beside (f : Field G) (p : Form × ℕ) (L : List (Party G)) := L.map fun y => ((f, y), p)
theorem beside_made : Made 200 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (field (G := G)) (_root_.Cost.both padded (seatList (G := G))))),
    Ev E z.w (beside z.a.1 z.a.2.1 z.a.2.2) (many (_root_.Cost.both (_root_.Cost.both field cnt) padded) 256) g (2 ^ 15) :=
  ⟨_, fun G E z => by unfold beside; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def psAt (l : Link G) := l.fields.flatMap fun f => beside f (f.pieceAt l.task l.party) (f.sources l.task l.party)
theorem psAt_eq : psAt l = (psOf l).map fun y => (y, y.1.pieceAt l.task y.2) := by
  simp only [psAt, psOf, beside, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun f _ => List.map_congr_left fun y m => ?_
  cases f <;> first | rfl | (rw [List.mem_singleton.1 m]; rfl)
theorem cut_eq' (p q : Bytes) : l.cut p q = (cutBy ((csOf l).map fun y => y.2.2) p).bind fun A => (cutBy ((psAt l).map fun y => y.2) q).bind
    fun B => some ⟨((csOf l).map fun y => (y.1, y.2.1)).zip A, ((psAt l).map fun y => y.1).zip B⟩ := by
  rw [cut_eq, psAt_eq, List.map_map, List.map_map]; simp only [Function.comp_def, List.map_id']
instance : Fact (260 ≤ 2 ^ 11) := ⟨by decide⟩
instance : Fact (512 ≤ 2 ^ 11) := ⟨by decide⟩
instance (priority := 500) {P : Poly} {φ} : Pay a π φ (P.pure β π) ⟨P.a, 0, 0, P.p, 0, 0, 0, P.b + P.q⟩ := ⟨fun _ z => by
  simp only [Nat.add_eq_zero_iff] at z; simp [Poly.at, Poly.pure, z]⟩
theorem paidAt {e : ℕ} {P Q : Poly} (u : a < 2 ^ 257) [h : Pay a π ⟨0, 0, 0, 0⟩ e P] (g : P.le Q) : e ≤ Q.pure a π := by
  simpa [Poly.at] using (h.out u (by simp only [Poly.le, decide_eq_true_eq] at g; exact g.1)).trans (Poly.mono g)
abbrev cutCost : Poly := ⟨63 * 2 ^ 38, 9 * 2 ^ 12, 0, 21 * 2 ^ 8, 0, 0, 0, 0⟩
variable (k)
theorem cut_made : Made (2 ^ 20) fun g => ∀ E β π [Lends E G k β π] a (x : Link G × Bytes × Bytes) w, a < 2 ^ 257 → _root_.Cost.both (wl β) (_root_.Cost.both (sized a) (sized a)) x w →
    Ev E w (x.1.cut x.2.1 x.2.2) (maybe (such cutRep (Cuts x.1))) g (cutCost.pure a π) := by
  apply Exists.intro; refine ⟨fun E β π L a x w ha h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have F := wl.fine h.1
    have C : Ev E w (csOf x.1) _ _ _ := (evFlat inferInstance fun z => inferInstance).fewer (cs_few L.ok.1 F)
    have P : Ev E w (psAt x.1) _ _ _ := (evFlat inferInstance fun z => call1 (f := fun y : _ × _ × _ => beside y.1 y.2.1 y.2.2)
      (beside_made.spec G E) (inferInstance : Ev E _ (z.a, z.a.pieceAt x.1.task x.1.party, z.a.sources x.1.task x.1.party) _ _ _)).fewer (b := 512)
      (by rw [← psAt, psAt_eq, List.length_map]; exact ps_few L.ok.1 F)
    apply Ev.mono (r := maybe cutRep)
    · apply C.keep; intro u hu; have : Has _ _ u := ⟨hu⟩
      apply (P.inRound (s := u)).keep; intro u' hu'; have : Has _ _ u' := ⟨hu'⟩
      rw [cut_eq']; exact Ev.into' inferInstance
    · intro u g; cases e : x.1.cut x.2.1 x.2.2 <;> rw [e] at g
      exacts [g, ⟨g.1, g.2, cuts L.ok.1 F e⟩]
    · exact paidAt ha (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem listed_eq (j : Party G) : x.listed j = (x.cs.find? fun y => y.1.2 = some j ∧ ¬ (fieldParts y.1.1).1 = 3).map fun y => (y.1.1, y.2) := by
  unfold Cut.listed; congr 2; funext y; obtain ⟨⟨f, s⟩, y⟩ := y; cases f <;> simp [fieldParts]
theorem find_eq (n : ℕ) {p : Field G → Option Y} (g : Field G → Y) (h : ∀ f, p f = if (fieldParts f).1 = n then some (g f) else none) :
    x.find p = (x.cs.find? fun y => (fieldParts y.1.1).1 = n).map fun y => (g y.1.1, y.2) := by
  unfold Cut.find; induction x.cs with
  | nil => rfl
  | cons y L ih => rw [List.findSome?_cons, List.find?_cons, h]; split_ifs with e <;> simp [e, ih]
theorem listed_made : Made (2 ^ 10) fun g => ∀ (G : Setup) E (x : Cut G × Party G) w, _root_.Cost.both cutRep cnt x w →
    Ev E w (x.1.listed x.2) (maybe (_root_.Cost.both field piece)) g (2 ^ 18) :=
  ⟨_, fun G E x w h => have : Has _ x w := ⟨h⟩
    Ev.le (by rw [listed_eq]; exact Ev.into' inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem word_eq : x.word = (x.cs.find? fun y => (fieldParts y.1.1).1 = 9).elim [] fun y => y.2 := by
  rw [Cut.word, find_eq 9 (fun f => (fieldParts f).2.2.2.2.2.2.1) fun f => by cases f <;> rfl]; cases List.find? _ _ <;> rfl
theorem word_makes : Makes k (2 ^ 10) (fun _ => cutRep (G := G)) Cut.word (fun _ _ => piece) ⟨2 ^ 16, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · beta_reduce; rw [word_eq]; exact Ev.into' inferInstance
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance {j : Party G} [h : Want E v (x, j) (_root_.Cost.both cutRep cnt) c m] : Ev E v (x.listed j) (maybe (_root_.Cost.both field piece))
    (.comp listed_made.code c) (m + 2 ^ 18 + 1) := h.out.comp (listed_made.spec G E (x, j))
instance {j : Party G} {r} [h : Ev E v ((x.listed j).elim [] fun y => y.2) r c m] : Ev E v (x.bytes j) r c m := h
variable {k} [Lends E G k β π]
instance [h : Ev E v x cutRep c m] : Ev E v x.word piece (.comp (word_makes k).code c) (m + Poly.pure ⟨2 ^ 16, 0, 0, 0, 0, 0, 0, 0⟩ β π + 1) :=
  (word_makes k).call h

def test (l : Link G) (f : Field G) (j : Party G) (e τ : Bytes) : W G Bool :=
  (fun b => !b) <$> down (.sec (.check (l.keys j) (l.tagged (fieldParts f).2.2.2.2.2.1 j l.party e) τ))
omit [Lends E G k β π] in
theorem spoiled_eq : l.spoiled x = (fun b : List Bool => ((((x.ps.zip b).filter fun y => y.2).map fun y => y.1).map fun y => y.1.2).toFinset) <$>
    x.ps.mapM fun z => if (fieldParts z.1.1).1 = 5 then test l z.1.1 z.1.2 (x.bytes z.1.2) z.2 else if (fieldParts z.1.1).1 = 6 then
      test l z.1.1 z.1.2 (z.2.take (z.2.length - 32)) (z.2.drop (z.2.length - 32)) else pure false := by
  unfold Link.spoiled; rw [filterM_eq, Functor.map_map]; congr 2; funext ⟨⟨f, j⟩, y⟩; cases f <;> rfl
variable (k)
omit [Lends E G k β π] in
theorem spoiled_does : Does k (2 ^ 18) (fun β => such (_root_.Cost.both (wl (G := G) β) (cutRep (G := G))) fun x => Cuts x.1 x.2) (fun x => x.1.spoiled x.2)
    (fun _ _ => seatSet) ⟨57 * 2 ^ 35, 9 * 2 ^ 9, 0, 3072, 0, 0, 512, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have := L.large.1
    apply wLe
    · beta_reduce; rw [spoiled_eq]; apply wMap
      · apply wAll; · infer_instance
        intro z e; apply wIte Ev.wantCode
        · intro g; unfold test; apply wMap
          · apply wCheck
            exacts [Ev.want, Ev.want, evShort Ev.wantCode (by
              have : z.a.2.length = 32 := by have := (h.2.ps _ e).2.2.1; revert g this; cases z.a.1.1 <;> simp [fieldParts]; exact fun h => h _ _ _ _ _ rfl rfl rfl rfl rfl
              omega)]
          · exact fun y => Ev.want (r := sized 2)
        intro _; apply wIte Ev.wantCode
        · intro g; unfold test; apply wMap
          · apply wCheck
            exacts [Ev.want, Ev.want, evShort Ev.wantCode (by rw [List.length_drop]; omega)]
          · exact fun y => Ev.want
        · exact fun _ => wPure Ev.want
      · intro z; apply Ev.toParties inferInstance
        refine le_trans (card_le_card fun j e => ?_) (card_seats (wl.fine h.1.1).ok)
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at e
        obtain ⟨_, ⟨y, e, rfl⟩, rfl⟩ := e
        exact mem_seats.1 (h.2.ps _ (List.of_mem_zip (a := y.1) (b := y.2) e.1).1).1
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Wire
