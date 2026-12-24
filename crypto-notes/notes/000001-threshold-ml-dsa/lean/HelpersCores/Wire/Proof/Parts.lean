import HelpersCores.Wire.Proof.Acts
/-! # Parts fit, and lists of calls keep the facts -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly Shape
open NunatakCores (Profile Parties Item Plan Vault Name Request View Chal onSlot)
open NunatakCores.Plain (Widths Ask Seen Safe Scene)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {K : ℕ} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ}
  {B : Book p Γ} {D : Desk C} {u : Below p Γ L} {α : Name} {k : Fin K} {t t' : Lay C K}

variable (ok : C.Ok) (okΓ : Γ.Ok) (okL : L.Ok ε) (i : Fine ω Q g key B D u fun _ => False) (h : Laid ω key B D u k t) (rowed : Rowed B D k t)
include ok okΓ okL i h rowed
omit okL in
theorem fits_part {r j T} (due : Due ω key B D u (.part r j T)) : (shape C K).Fits (unif _) ε t.1 t.2 (.part (k, r) j T : Step C K) := by
  intro hj new last
  have veil {α c a} (x : Has B D α fun X => c = X.crew ∧ a ∈ X.R \ C.bad ∧ B.tops α (Γ.hidden c) ≠ none) :
      t.1.rows (k, .overTop α c a) ≠ none ∧ t.1.rows (k, .overMask α c a) ≠ none := by
    obtain ⟨X, r, f⟩ := i.facts ok okΓ x.1
    obtain ⟨-, _, e, rfl, ha, z⟩ := x
    cases f.unique e
    exact ((rowed.rows i f (i.whole.base.sound.tops _ _ z)).1 a ha).2.2
  cases r with
  | xi | tag | top | pair => exact due.elim
  | sub | mask => exact (if_pos trivial).mpr fun e => (h.seeds _ _ e).1 rfl
  | overTop => exact (if_neg id).mpr ⟨(veil due.1).1, fun κ => by rw [(h.rows _ (veil due.1).1).2]; exact due.2 _⟩
  | overMask => exact (if_neg id).mpr ⟨(veil due.1).2, fun κ => by rw [(h.rows _ (veil due.1).2).2]; exact due.2 _⟩
  | stored α c a =>
    obtain ⟨X, r, f⟩ := i.facts ok okΓ due.1
    obtain ⟨-, _, e, rfl, ha, th, rfl⟩ := due
    cases f.unique e
    have all (l) (hl : l ∈ Γ.honest r.crew) : l ∈ B.third α := by
      by_cases e : l = j
      exacts [e ▸ th, h.parts α _ a l (last l (mem_erase.2 ⟨e, f.crew ▸ hl⟩))]
    have nonce : r.Names α.1 α.2 (.nonce X.plan.nonce) := ⟨f.size, f.plan ▸ .inl rfl⟩
    have row := ((rowed.rows i f (i.whole.replied (i.whole.extra.spent α j _ (i.spent f.at th nonce)).1)).1 a ha).2.1
    refine (if_neg id).mpr ⟨row, fun κ => ?_⟩
    rw [(h.rows _ row).2]
    simp only [rowIn, f.front, Option.elim_some, storedPoint, stored_point ok]
    refine congrArg (fun V => C.six (_ • point C.pt C.plus V _ a)) ?_
    cases e : D.vals α with
    | some v => obtain ⟨κ, x, rfl⟩ := i.vals α v e; cases x.symm.trans f.round; rfl
    | none =>
      obtain ⟨v, z⟩ : ∃ v, ∀ l ∈ Γ.honest r.crew, B.replies α l = some v := by_contra fun z => i.split α r id f.at all z e
      rw [i.truth_all okΓ f z fun y hy => i.opened α r y v id f.at hy fun l hl => ⟨z l hl, i.spent f.at (all l hl) hy⟩, f.crew, z _ (okΓ.hidden _)]
      simp only [Option.getD_none, Option.map_some, Option.getD_some, view, secrets, show key.pub.2 = Common.image key.1.2 key.2 from rfl,
        show key.pub.1.2 = key.1.2 from rfl, Common.image, scale_add, smul_add, app_add, app_nsmul, app_scale, smul_smul]
      abel

omit rowed in
theorem walks_act {y : Act C} (due : Due ω key B D u y) (rowed : (∃ r, y = .row r) ∨ Rowed B D k t) :
    Walks ε ω Q g key (fun _ u' t' => u' = u ∧ Laid ω key B D u k t' ∧ Beside ω k t t' ∧ ∀ r, y = .row r → t'.1.rows (k, r) ≠ none)
      (y.run ω key.pub (secrets ω key u) B D k) u t := by
  cases y with
  | row r =>
    refine ⟨by cases r <;> first | exact id | exact due.elim, fun o ho => ?_⟩
    obtain ⟨m, e⟩ := moved_row ho
    exact ⟨rfl, h.moved m (by rintro _ _ ⟨⟨⟩, rfl⟩; exact ⟨due, rfl⟩) nofun nofun nofun, m.beside (by rintro _ _ ⟨rfl, -⟩; rfl) nofun nofun nofun,
      by rintro _ ⟨⟩; exact e⟩
  | send j l =>
    have fit := fits_send ok okΓ okL i h (rowed.resolve_left nofun) due
    refine ⟨fit, fun o ho => ?_⟩
    have m := moved_send fit ho
    have sent (l' n x) (e : (k, l') = (k, l) ∧ n = j ∧ x = fun κ : Keys Γ L K => sendIn ω key.pub (secrets ω key u) B D j l fun i => κ (k, i)) :
        SentOk key B D n l' ∧ x = fun κ => sendIn ω key.pub (secrets ω key u) B D n l' fun i => κ (k, i) := by obtain ⟨⟨⟩, rfl, rfl⟩ := e; exact ⟨due, rfl⟩
    refine ⟨rfl, h.moved m nofun sent nofun fun r v ⟨a, b, c, d⟩ => ?_, m.beside nofun (by rintro _ _ _ ⟨rfl, -⟩; rfl) nofun fun r v e => lead_key e.1, nofun⟩
    cases l with
    | low | resp | own => cases a
    | top α c a msg => cases a; exact ⟨d nofun, msg, b⟩
    | lock α c' R v' w ow =>
      simp only [shape, Option.mem_def] at a
      split_ifs at a with z
      obtain rfl : Row.pair α ow = r := (Prod.mk.inj (Option.some.inj a)).2
      refine ⟨⟨c', R, v', w, z, b⟩, fun e => ?_⟩
      obtain ⟨X, r, f⟩ := i.facts ok okΓ due.1
      have all (n) (hn : n ∈ Γ.honest c') : SentOk key B D n (.lock α c' R v' w ow) :=
        (m.sent _ n).elim (fun x => (h.sent _ n (x.1 ▸ b n hn)).1) fun x => (sent _ n _ x.2).1
      obtain ⟨fx, _, e', rfl, -⟩ := due
      cases f.unique e'
      have sp (n) (hn : n ∈ Γ.honest X.crew) : B.replies α n = some v' ∧ B.answers α n = some w := let ⟨_, _, _, _, _, _, z⟩ := all n hn; z
      have op (y) (hy : r.Names α.1 α.2 y) : y ∈ B.opened α := i.opened α r y v' id f.at hy fun n hn =>
        ⟨(sp n (f.crew ▸ hn)).1, i.spent f.at (i.whole.extra.answered α n (by rw [(sp n (f.crew ▸ hn)).2]; nofun)) hy⟩
      refine ⟨fx, X, f.front, v', w, sp, fun y hy => op y ⟨f.size, f.plan ▸ hy⟩, ?_⟩
      rw [← i.truth_all okΓ f (fun n hn => (sp n (f.crew ▸ hn)).1) op]
      refine by_contra fun ne : ¬ Agrees B α v' w => c e ?_
      simp only [claim, f.front, Option.bind_some, if_neg (mem_sdiff.1 z).2, if_neg ne]
  | part r j T =>
    refine ⟨fits_part ok okΓ i h (rowed.resolve_left nofun) due, fun o ho => ?_⟩
    have m := moved_part ho
    refine ⟨rfl, h.moved m nofun nofun ?_ ?_, m.beside nofun nofun (by rintro _ _ ⟨rfl, -⟩; rfl) (by rintro _ _ ⟨rfl, -⟩; rfl), nofun⟩
    · rintro α c a _ ⟨⟨⟩, rfl⟩; exact let ⟨_, _, _, _, _, z, _⟩ := due; z
    · rintro _ v ⟨⟨⟩, e⟩
      cases r with
      | top | pair => exact due.elim
      | sub | mask => exact ⟨e, due⟩
      | _ => trivial
omit rowed in
theorem walks_all {l : List (Act C)} (due : ∀ y ∈ l, Due ω key B D u y) (rowed : (∀ y ∈ l, ∃ r, y = .row r) ∨ Rowed B D k t) :
    Walks ε ω Q g key (fun _ u' t' => u' = u ∧ Laid ω key B D u k t' ∧ Beside ω k t t' ∧ ∀ r, .row r ∈ l → t'.1.rows (k, r) ≠ none)
      (runAll ω key.pub (secrets ω key u) B D k l) u t := by
  induction l generalizing t with
  | nil => exact ⟨rfl, h, .refl, nofun⟩
  | cons y l ih =>
    refine .seq ((walks_act ok okΓ okL i h (due y List.mem_cons_self) (rowed.imp_left (· y List.mem_cons_self))).mono ?_)
    rintro o _ t₁ ⟨rfl, h₁, b₁, r₁⟩
    refine .seq ((ih h₁ (fun z hz => due z (List.mem_cons_of_mem _ hz)) (rowed.imp (fun x z hz => x z (List.mem_cons_of_mem _ hz)) b₁.rowed)).mono ?_)
    rintro _ _ t₂ ⟨rfl, h₂, b₂, r₂⟩
    exact ⟨rfl, h₂, b₁.trans b₂, fun r hr => (List.mem_cons.1 hr).elim (fun e => b₂.1 _ (r₁ r e.symm)) (r₂ r)⟩
end HelpersCores.Wire
