import Refine.Freshet.Proof.Carry.Rel
/-! # A request reduces to the specification's step -/
noncomputable section
namespace Refine.Freshet.Whole.Frame
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

/-! ## The states after a call -/

/-- The calls that go to the process of the session. -/
def Later : Ask → Prop | .hello | .join .. => False | _ => True
/-- The later calls that are no votes. -/
def Calm : Ask → Prop | .hello | .join .. | .notarize _ | .finalize .. | .pass .. => False | _ => True
omit [Lock] in
theorem Calm.later {c : Ask} (h : Calm c) : Later c := by cases c <;> trivial
def replyOf (r : Told) : List Bytes := ((r.bind (·.toOption)).map (·.1)).getD []
def signedOf (r : Told) : Option Bytes := (r.bind (·.toOption)).bind (·.2)
section After
variable (g : Group) (T : Y.Table) (a : Rho × Mat) (s : State Y) (κ : Fin Y.U) (l : Party Y) (c : Ask) (R : Fresh Y)
/-- The game's notes of party l after the call. -/
def noted (x x' : Local) (r : Told) : Notes Y :=
  (s.notes κ l).after g l R (gotOf g T (fun j => DealOut.got (outOf T a.2 κ j)) κ l c) x c x' (replyOf r)
/-- The game's state with the new process, notes and mark on links. -/
def moved (p p' : Proc) (r : Told) : State Y := { s with
  hall := s.hall.leave Proc.read .gone κ l p' c, notes := update s.notes κ (update (s.notes κ) l (noted g T a s κ l c R p.read p'.read r))
  sound := s.sound ∧ Genuine g (s.notes κ) l p.read c ∧ Apart (update (s.notes κ) l (noted g T a s κ l c R p.read p'.read r)) ∧ Alone s κ l c }
/-- What the game shows beside the reply, and its next state. -/
def closed (p p' : Proc) (r : Told) : More Y × State Y :=
  let t := noted g T a s κ l c R p.read p'.read r; let s₁ := moved g T a s κ l c R p p' r
  match p.read, c, p'.read, r with
    | .joined x, .deal req, .dealt _, _ => let secret := secretsOf g x (bytes req.val) R
      (some (outOf T a.2 κ l, fun m => if m ∈ Y.C then (secret m, streamsOf g T κ l R m) else ([], [])), { s₁ with
        streams := update s.streams κ (update (s.streams κ) l (streamsOf g T κ l R)), secrets := newSecrets l t ++ s.secrets
        misled := s.misled ∨ ¬ TrueKeys g (s.notes κ) l x (bytes req.val)
        sound := s₁.sound ∧ Unmet g s.notes l x (bytes req.val) ∧
          (∀ y ∈ newSecrets l t, y ∉ s.tried) ∧ ∀ m : Party Y, pair t.sid (l + 1) (m + 1) ++ secret m ∉ s.tried
        found := s.found ∨ ∃ y ∈ s.tried, Hidden s₁.notes s.shown y })
    | .spared x, .show dealers, _, some (.ok _) => (none, { s₁ with shown := s.shown ⊔ Shows κ l x (bytes dealers.val) })
    | .echoed _, _, .spared _, _ => (none, { s₁ with pads := update s.pads κ (update (s.pads κ) l fun j => .ofFn (R.pad j)) })
    | .opened _, _, .voter τ _, _ => (none, { s₁ with vouched := (τ.tab ++ τ.terms.bytes) :: s.vouched, sound := s₁.sound ∧ Sole s κ τ })
    | .voter τ _, .finalize M _, _, some (.ok _) => (none, { s₁ with
        finals := (l, τ.terms.keyFor (Y.view (bytes M.val)), bytes M.val) :: s.finals
        votes := (κ, l, true, bytes M.val) :: s.votes, fooled := s.fooled ∨ s.Few κ false (bytes M.val) })
    | .voter .., .notarize M, _, some (.ok _) => (none, { s₁ with votes := (κ, l, false, bytes M.val) :: s.votes })
    | .voter τ _, .pass final view, _, some (.ok _) =>
      (none, { s₁ with plains := (τ.terms.place view.val).toOption.toList.map (κ, l, final, ·) ++ s.plains })
    | _, _, _, _ => (none, s₁)
end After
/-- What the reduction keeps after it served the call c on the process x with the result v. -/
def relayed (g : Group) (κ : Fin Y.U) (l : Party Y) (R : Fresh Y) (t : Kept Y) (x : Local) (c : Ask) (v : Served Y) : Kept Y := { v.2.2.2.2 with
  hall := t.hall.leave id .gone κ l v.1 c
  notes := update t.notes κ (update (t.notes κ) l ((t.notes κ l).after g l R v.2.2.2.1 x c v.1 (replyOf v.2.1)))
  signed := (signedOf v.2.1).toList.map (l, ·) ++ t.signed }

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {g : Group} {grp : prepare.shape.Group}
  {s s' : State Y} {t t' : Kept Y} {m m' m'' : Dealing.State Y.G} {R R' : Fresh Y} {p p' : Proc} {r : Told}

/-! ## Parts of the relation -/

theorem good (h : Rel T a k s t m) (hg : s.group = some grp) (κ l) : (s.hall.proc κ l).Good (groupOf Y a grp) :=
  ((h.group grp hg).2.2.2.2.2.2.1 κ l).1
theorem lifts (h : Rel T a k s t m) (hg : s.group = some grp) (κ) (hl : l ∉ Y.C) :
    Lifts T a (groupOf Y a grp) κ l t m (t.hall.proc κ l) (s.hall.proc κ l).read := ((h.group grp hg).2.2.2.2.2.2.1 κ l).2 hl
theorem facts (h : Rel T a k s t m) (hg : s.group = some grp) (κ) : SessionFacts T a (groupOf Y a grp) κ s t m :=
  (h.group grp hg).2.2.2.2.2.2.2.1 κ
theorem signedAt (h : Rel T a k s t m) (hg : s.group = some grp) {i b} (hb : (i, b) ∈ t.signed) (hr : Reserved i b) :
    SignedAt T (groupOf Y a grp) t m i b := (h.group grp hg).2.2.2.2.2.2.2.2 i b hb hr

/-- The relation reads neither the secrets nor the mark on links. -/
theorem rel_marks (h : Rel T a k s t m) (x y z w) : Rel T a k { s with secrets := x, tried := y, sound := z, found := w } t m :=
  { h with group := fun grp hg => let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.group grp hg
      ⟨h1, h2, h3, h4, h5, h6, h7, fun κ => ⟨(h8 κ).apart, fun i => { (h8 κ).each i with }⟩, h9⟩ }

/-! ## A request -/

theorem closes_eq : closes g T a k s κ l c R p p' r = if ¬ s.hall.Admits κ c p'.read then pure ((none, none), { s with
      sound := s.sound ∧ ∀ κ', s.hall.names κ' = some (noted g T a s κ l c R p.read p'.read r).sid → shapeOf (Y.sh κ') = shapeOf (Y.sh κ) })
    else (fun y => ((y, (closed g T a s κ l c R p p' r).1), (closed g T a s κ l c R p p' r).2)) <$> signed (fun b => sample (Y.sign (k l).2 b)) r := rfl
theorem relay_ask {pub mb} (hm : t.members = some mb) (h : ¬ (t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits)) : relay a pub (.ask κ l c) t =
    sample (Fresh.law Y) >>= fun R => let x := t.hall.enter id .idle .gone κ l c
      serves (Y.group mb a) κ l R t x c >>= fun v => if ¬ t.hall.Admits κ c v.1 then pure ((none, none), t) else
        (fun said => ((said, v.2.2.1), relayed (Y.group mb a) κ l R t x c v)) <$> signed (askSign l) v.2.1 := by
  rw [relay]
  simp only [hm, if_neg h]
  refine congrArg _ (funext fun R => congrArg _ (funext fun ⟨x', r, more, got, t'⟩ => ?_))
  rcases r with _ | _ | ⟨_, _ | _⟩ <;> rfl
theorem coupled_right {α β γ : Type} {S : α → γ → Prop} {u : PMF α} (q : PMF β) {f : β → PMF γ}
    (h : ∀ b ∈ q.support, Coupled S 1 0 u (f b)) : Coupled S 1 0 u (q.bind f) := fun F F' h1 hF => by
  rw [one_mul, add_zero, mean_bind]
  exact le_mean _ fun b hb => by simpa using h b hb F F' h1 hF
theorem coupled_via {α β γ : Type} {S : β → γ → Prop} {u : PMF α} {e : α → α} (he : u.map e = u) {f : α → PMF β} {f' : α → PMF γ}
    (h : ∀ b, Coupled S 1 0 (f b) (f' (e b))) : Coupled S 1 0 (u.bind f) (u.bind f') := fun F F' h1 hF => by
  rw [one_mul, add_zero, mean_bind, mean_bind]
  conv_rhs => rw [← he, mean_map]
  exact mean_mono _ fun b _ => by simpa using h b F F' h1 hF
theorem coupled_left {α β : Type} {S : α → β → Prop} {u : PMF α} (q : PMF β) (h : ∀ x ∈ u.support, ∀ y, S x y) : Coupled S 1 0 u q :=
  fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact mean_le _ fun x hx => le_mean _ fun y _ => hF x y (h x hx y)
/-- Both sides sign alike. -/
theorem coupled_signed (r : Told) : Coupled (fun y v => y = v.1 ∧ v.2 = m) 1 0
    (Common.fixed (fun _ => ()) (signed (fun b => sample (Y.sign (k l).2 b)) r : Play Said)) (below T a k (signed (askSign l) r) m) := by
  rcases r with _ | _ | ⟨r, _ | b⟩
  iterate 3 exact Coupled.pure ⟨rfl, rfl⟩
  rw [signed, signed, below_map, below_askSign, Fix.map, Fix.sample, PMF.map_comp]
  exact ((Coupled.refl _).mono (fun _ _ e => ⟨e ▸ rfl, rfl⟩) le_rfl le_rfl).map
theorem me_val (ok : Y.Ok) (l : Party Y) : (⟨.ofNat _ (l.val + 1)⟩ : Usize).val = l.val + 1 := by
  have := ok.size.2
  have := l.isLt
  show (l.val + 1) % 2 ^ _ = _
  refine Nat.mod_eq_of_lt ?_
  rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega
/-- The process that serves a call is good, and bears the number of its party. -/
theorem entered (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) : let p := s.hall.enter Proc.read .idle .gone κ l c
    p.Good (groupOf Y a grp) ∧ (∀ x, p.read = .greeted x → x.me = l + 1) ∧ ∀ x, p.read = .opened x → x.session.me = l + 1 := by
  have L := lifts h hg κ hl
  have later : (s.hall.proc κ l).Good (groupOf Y a grp) ∧ (∀ x, (s.hall.proc κ l).read = .greeted x → x.me = l + 1) ∧
      ∀ x, (s.hall.proc κ l).read = .opened x → x.session.me = l + 1 := by
    refine ⟨good h hg κ l, fun x e => ?_, fun x e => ?_⟩ <;> rw [e] at L <;> cases hz : t.hall.proc κ l <;> rw [hz] at L <;>
      first | exact L.elim | exact congrArg Session.me L.session
  cases c with
  | hello => exact ⟨trivial, fun _ e => (by cases e), fun _ e => (by cases e)⟩
  | join n lives =>
    simp only [Hall.enter]
    split
    · cases e : s.hall.pool[n]? with
      | none => exact ⟨trivial, fun _ e => (by cases e), fun _ e => (by cases e)⟩
      | some y =>
        by_cases c : y.1 = l
        · obtain ⟨u, v⟩ := (h.group grp hg).2.2.2.2.2.1 y (List.mem_of_getElem? e)
          simp only [Option.filter, c, decide_true, if_true, Option.map_some, Option.getD_some]
          refine ⟨u, fun x e => ?_, fun x e => ?_⟩ <;> rw [e] at v <;> rcases v with v | ⟨_, v, w⟩ <;> cases v
          exact c ▸ w
        · simp only [Option.filter, c, decide_false, Bool.false_eq_true, if_false, Option.map_none, Option.getD_none]
          exact ⟨trivial, fun _ e => (by cases e), fun _ e => (by cases e)⟩
    · exact ⟨trivial, fun _ e => (by cases e), fun _ e => (by cases e)⟩
  | _ => exact later
/-- A request of any kind. -/
theorem follows_any (h : ∀ s t m grp, Rel T a k s t m → s.group = some grp → l ∉ Y.C → c.Fits →
    let g := groupOf Y a grp; let p := s.hall.enter Proc.read .idle .gone κ l c; let x := t.hall.enter id .idle .gone κ l c
    ∃ e : Fresh Y → Fresh Y, (Fresh.law Y).map e = Fresh.law Y ∧ ∀ R p' r, p'.Good g →
      (p'.read, r) = under g κ l R (oraclesFor g T a s κ l R p.read c) p.read c → ∀ v ∈ (below T a k (serves g κ l (e R) t x c) m).support,
        (¬ s.hall.Admits κ c p'.read → ¬ t.hall.Admits κ c v.1.1 ∧ v.2 = m) ∧
        (s.hall.Admits κ c p'.read → (closed g T a s κ l c R p p' r).2.sound → t.hall.Admits κ c v.1.1 ∧ (v.1.2.2.2.2.Stopped ∨
          v.1.2.1 = r ∧ v.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
            Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l (e R) t x c v.1) v.2))) : Follows T a k (.ask κ l c) := by
  intro s t m rel _
  have mem := rel.members
  cases hg : s.group with
  | none =>
    rw [hg] at mem
    rw [host, relay]; simp only [hg, ← mem]
    exact Coupled.pure (.inr (.inr ⟨rfl, rel⟩))
  | some grp =>
    rw [hg] at mem
    by_cases hc : l ∈ Y.C ∨ ¬ c.Fits
    · rw [host, relay]; simp only [hg, ← mem, Option.map_some]
      rw [if_pos hc, if_pos (.inr hc)]
      exact Coupled.pure (.inr (.inr ⟨rfl, rel⟩))
    obtain ⟨hl, hf⟩ := not_or.1 hc
    obtain ⟨e, he, h⟩ := h s t m grp rel hg hl (not_not.1 hf)
    rw [relay_ask mem.symm (fun d => d.elim rel.running hc), host]
    simp only [hg]
    rw [if_neg hc, Fix.bind, Fix.sample, below_bind, below_sample, PMF.bind_map]
    refine coupled_via he fun R => ?_
    obtain ⟨h1, h2, h3⟩ := entered (c := c) (κ := κ) rel hg hl
    obtain ⟨p', r, e1, e2, e3⟩ := run_step (X := Y.X (oraclesFor (groupOf Y a grp) T a s κ l R (s.hall.enter Proc.read .idle .gone κ l c).read c))
      ⟨rel.ok.wide, runs_for rel.ok _ T a s κ l R _ c, (rel.group grp hg).1, (rel.group grp hg).2.2.2.1⟩ (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l)
      h1 (not_not.1 hf)
    rw [me_val rel.ok, show bytes (arr 64#usize R.seed).val = .ofFn R.seed from bytes_arr 64#usize R.seed] at e3
    replace h := h R p' r e2 (e3 h2 h3)
    simp only [e1, Option.elim_some, Function.comp, closes_eq, below_bind]
    refine coupled_right _ fun v hv => ?_
    obtain ⟨h4, h5⟩ := h v hv
    by_cases ad : s.hall.Admits κ c p'.read
    · rw [if_neg (not_not.2 ad), Fix.map]
      by_cases sd : (closed (groupOf Y a grp) T a s κ l c R (s.hall.enter Proc.read .idle .gone κ l c) p' r).2.sound
      · obtain ⟨h6, h7⟩ := h5 ad sd
        rw [if_neg (not_not.2 h6), below_map]
        rcases h7 with h7 | ⟨h7, h8, h9⟩
        · exact (Coupled.of_forall _ fun _ _ _ => .inr (.inl h7)).map
        · rw [h7]
          exact ((coupled_signed r).mono (fun y w ⟨e, e'⟩ => .inr (.inr ⟨by rw [e, h8], e' ▸ h9⟩)) le_rfl le_rfl).map
      · refine coupled_left _ fun x hx _ => .inl ?_
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
        exact sd
    · obtain ⟨h6, h7⟩ := h4 ad
      rw [if_pos ad, if_pos h6, h7]
      exact Coupled.pure (.inr (.inr ⟨rfl, rel_marks rel _ _ _ _⟩))
theorem enter_later {α : Type} (hc : Later c) (H : Hall Y α) (rd i o) : H.enter rd i o κ l c = H.proc κ l := by
  cases c <;> first | exact hc.elim | rfl
theorem leave_later {α : Type} (hc : Later c) (H : Hall Y α) (rd o q) : H.leave rd o κ l q c = H.put κ l q := by
  cases c <;> first | exact hc.elim | rfl
theorem admits_later {α : Type} (hc : Later c) (H : Hall Y α) (x) : H.Admits κ c x := by
  cases c <;> first | exact hc.elim | trivial
/-- **A request to the process of a session.** The map e couples the fresh values. It is enough to compare the specification's step with each
result of the reduction's service. -/
theorem follows_ask (hc : Later c) (h : ∀ s t m grp, Rel T a k s t m → s.group = some grp → l ∉ Y.C → c.Fits →
    let g := groupOf Y a grp; let p := s.hall.proc κ l; let x := t.hall.proc κ l
    ∃ e : Fresh Y → Fresh Y, (Fresh.law Y).map e = Fresh.law Y ∧ ∀ R p' r, p'.Good g →
      (p'.read, r) = under g κ l R (oraclesFor g T a s κ l R p.read c) p.read c → (closed g T a s κ l c R p p' r).2.sound →
      ∀ v ∈ (below T a k (serves g κ l (e R) t x c) m).support, v.1.2.2.2.2.Stopped ∨
        v.1.2.1 = r ∧ v.1.2.2.1 = (closed g T a s κ l c R p p' r).1 ∧
          Rel T a k (closed g T a s κ l c R p p' r).2 (relayed g κ l (e R) t x c v.1) v.2) : Follows T a k (.ask κ l c) :=
  follows_any fun s t m grp rel hg hl hf => by
    obtain ⟨e, he, h⟩ := h s t m grp rel hg hl hf
    simp only [enter_later hc]
    exact ⟨e, he, fun R p' r h1 h2 v hv => ⟨fun c => (c (admits_later hc _ _)).elim, fun _ sd => ⟨admits_later hc _ _, h R p' r h1 h2 sd v hv⟩⟩⟩


end Refine.Freshet.Whole.Frame
