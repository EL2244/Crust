import MoulinMajority.Adaptive.OnBytes.Counted.Proof.VaultShow
/-! # One step of a link -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Safe
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal MoulinMajority.Counted.Programs.Safe
variable {G : Setup} (k : Kit G) (ideal : Bool)

def others (l : Link G) : List (Party G) := l.others.filter fun j => l.n = 1 ∧ (¬ ideal ∨ j ∈ l.apart)
def within (t : Task G) : Cost.Rep (Party G) := fun j w => seat j w ∧ j ∈ seats t
theorem evOthers {E v c m β π} {l : Link G} [Lends E G k β π] (h : Ev E v l (link β) c m) (hs : l.party ∈ seats l.task) : Ev E v l.others
    (many (within l.task) 255) (.comp eraseList_made.code (.pair (.comp (Adaptive.Code.seats_made G).code (.comp (placeCode 1) c)) (.comp (placeCode 0) c)))
    (2 * m + 2 ^ 19 + 2 * π) := by
  obtain ⟨_, _, -, ha, -⟩ := h.out
  exact ((Ev.want (e := (seats l.task, l.party)) (r := Cost.both (many seat 256) seat)).comp fun u p =>
    eraseList_made.spec G E ⟨_, u, p⟩ (nodup_seats (link_seat ha).1)).mono
    (fun _ p => (many_imp p fun x hx _ q => ⟨q, List.mem_of_mem_erase hx⟩).le (others_le (link_seat ha).1 hs)) (by omega)
instance {t : Task G} : Cost.Sub (within t) seat := ⟨fun _ _ h => h.1⟩
theorem others_made : Made (2 ^ 12) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) a, link β l a → l.party ∈ seats l.task →
    Ev E a (others ideal l) (many (within l.task) 255) c (2 ^ 28 + 2 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l a ha hs => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have := (flag_made ideal).spec E
    have O := evOthers k (E := E) (ev_id ha) hs
    have := O.as (r' := many seat 255) fun _ => Sub.out _ _
    refine (Ev.want (e := l.others.filter fun j => l.n = 1 ∧ (¬ ideal ∨ j ∈ l.apart)) (r := many seat 255)).mono (fun _ p => (many_imp p fun x hx _ q =>
      ⟨q, List.mem_of_mem_erase (List.mem_of_mem_filter hx)⟩).le p.1) (by norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
def given : Cost.Rep (PairStreams × PairStreams) := fun y w => maybe arcs (some y) w
instance : Narrow' given (2 ^ 36 + 4) := ⟨fun y w h => Narrow'.out (r := maybe arcs) (some y) w h⟩
theorem named_made : Made (2 ^ 18 + 2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ B (l : Link G) a, link β l a → l.party ∈ seats l.task →
    Cost.Ex E δ (lowPort G β φ B ideal) a ((others ideal l).mapM fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party)
           (fun x => fits (2 ^ 45) (table (maybe arcs)) (x.lookup ·)) c (138800000000000 + 465122 * π + 38760 * φ.sec) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ B l a ha hs => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    apply exLe
    · apply Ex.recode (r := many (Cost.both seat given) 255)
      · apply exMapM ((others_made k ideal).spec E β π l a ha hs)
        intro z
        have : Has seat z.a z.w := ⟨z.ok.1⟩
        apply exSeq (exArc k Ev.want Ev.want Ev.want Ev.want z.ok.2) fun _ => exArc k Ev.want Ev.want Ev.want Ev.want z.ok.2
        intro x y
        refine evBoth Ev.want (((evTag 1).two ((Ev.want (e := x.a) (r := arc)).two (ev_snd y.ok))).as ?_)
        rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, q⟩
        exact ⟨rfl, ⟨p, q⟩, by have := p.2; have := q.2; simp only [Val.snd, Val.size]; omega⟩
      · refine fun z => (evLooks (ev_id z.ok)).as fun t p => ⟨fun j => ?_, p.1.trans (by norm_num)⟩
        have q := p.2 j
        beta_reduce
        cases e : z.a.lookup j <;> rw [e] at q <;> exact q
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem dithers_made : Made (2 ^ 14) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ B (l : Link G) a, link β l a →
    Cost.Ex E δ (lowPort G β φ B ideal) a (if l.n = 2 ∧ ¬ ideal then l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow)
           else pure []) (fun d => diths (d.getD · 0)) c (2 ^ 28 + 192 * π + 64 * φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ B l a ha => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have := (flag_made ideal).spec E
    apply exLe
    · apply Ex.recode (r := many (pairs 70) 64)
      · apply exIte inferInstance
        · intro _
          rw [List.zipIdx_eq_zip_range', ← List.range_eq_range']
          apply exMapM (r := Cost.both cnt (sized (wd 64))) Ev.want
          exact fun z => exDith Ev.want (evDither k Ev.want evCode) Ev.want
        · exact fun _ => exPure Cost.evNil
      · intro z
        have := noPair_made.spec E
        exact (evDiths (E := E) (v := z.w) (d := (z.a.getD · 0)) fun i _ => Ev.want (e := z.a.getD i.a 0)).as fun _ => id
    · norm_num only [wd_eq, size_lit, if_false, if_true]; omega
  · exact Sized.out.trans (by decide +kernel)
section
variable {E : Library} {v : Val} {β : ℕ} {δ φ B} {e : ℕ} {r : Broadcast G} {p : Private G} {c₁ c₂ c₃ c₄ c₅ : Code} {m₁ m₂ m₃ m₄ m₅ : ℕ} [Fair G]
omit [Fair G] in
theorem evPriv {x y z} (h₁ : Ev E v x (fits (2 ^ 45) (table (maybe arcs))) c₁ m₁) (h₂ : Ev E v y (sides (mostly vals)) c₂ m₂)
    (h₃ : Ev E v z seatSet c₃ m₃) : Ev E v (⟨x, y, z⟩ : Private G) privE (.pair c₁ (.pair c₂ (.pair c₃ (.num 0)))) (m₁ + (m₂ + (m₃ + 1 + 1) + 1) + 1) :=
  (h₁.two (h₂.two (h₃.two evEnd))).as (by rintro _ ⟨_, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, rfl⟩; exact ⟨_, _, _, rfl, q₁, q₂, q₃⟩)
theorem exReply {d y} (h₁ : Ev E v e cnt c₁ m₁) (h₂ : Ev E v r (common β) c₂ m₂) (h₃ : Ev E v p privE c₃ m₃) (h₄ : Ev E v d diths c₄ m₄)
    (h₅ : Ev E v y vals c₅ m₅) : Cost.Ex E δ (lowPort G β φ B ideal) v (bare (.reply e r p d y)) said
      (sendCode 0 (.pair (.num 8) (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.pair c₅ (.num 0))))))))
      (m₁ + m₂ + m₃ + m₄ + m₅ + 2 ^ 45 + 2 ^ 42 + 2 ^ 32 + 2 * β + φ.move + 120) :=
  exLe (exBare (x := .reply e r p d y) 8 (2 ^ 45 + 2 ^ 42 + 2 ^ 32 + 2 * β) ((evTag 8).two (h₁.two (h₂.two (h₃.two (h₄.two (h₅.two evEnd)))))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, _, _, rfl, q₄, _, _, rfl, q₅, rfl⟩
    have := q₁.2; have := common_size q₂; have := privE_size q₃; have := q₄.1; have := q₅.1.2
    exact ⟨⟨_, _, _, _, _, rfl, q₁, q₂, q₃, fun _ => ⟨q₄, q₅⟩, by omega⟩, rfl, by norm_num only [Val.size, size_lit, Nat.size_zero] at *; omega⟩))
    (by norm_num only [size_lit, beneathPort, port]; omega)
theorem exNext (h₁ : Ev E v e cnt c₁ m₁) (h₂ : Ev E v r (common β) c₂ m₂) (h₃ : Ev E v p priv c₃ m₃) :
    Cost.Ex E δ (lowPort G β φ B ideal) v (bare (.next e r p)) said (sendCode 0 (.pair (.num 9) (.pair c₁ (.pair c₂ (.pair c₃ (.num 0))))))
           (m₁ + m₂ + m₃ + 2 ^ 45 + 2 ^ 42 + 2 ^ 32 + 2 * β + φ.move + 120) :=
  exLe (exBare (x := .next e r p) 9 (2 ^ 45 + 2 ^ 42 + 2 ^ 32 + 2 * β) ((evTag 9).two (h₁.two (h₂.two (h₃.two evEnd)))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, rfl⟩
    have := q₁.2; have := common_size q₂; have := priv_size q₃
    exact ⟨⟨_, _, _, rfl, q₁, q₂, q₃⟩, rfl, by norm_num only [Val.size, size_lit, Nat.size_zero] at *; omega⟩))
    (by norm_num only [size_lit, beneathPort, port]; omega)
omit [Fair G] in
theorem evBlank : Ev E v (0 : Vals) vals (.num 0) 1 :=
  ⟨num 0, 1, rfl, ⟨⟨fun _ => by rw [get_zero]; exact ⟨⟨rfl, by decide⟩, rfl, by decide⟩, by decide⟩, fun _ _ => rfl⟩, le_rfl⟩
end
def seen : Cost.Rep (StepCall.Reply (G := G) (.move (.online .look))) := fun y => looked y.2
theorem exLook {E v β δ φ B} : Cost.Ex E δ (lowPort G β φ B ideal) v (bare (.move (.online .look))) seen (sendCode 0 (.pair (.num 5) (.num 0)))
    (φ.ora + 120) :=
  exLe (exBare (x := .move (.online .look)) 5 8 ((evTag 5).two evEnd) (by rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨⟨rfl, nofun⟩, rfl, by decide⟩))
    (by norm_num [beneathPort, port, moveFee, size_lit]; omega)
scoped instance {E v c m} {y : StepCall.Reply (G := G) (.move (.online .look))} [h : Ev E v y seen c m] :
    Ev E v y.2.1.length cnt (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) := h.place 0 fun _ ⟨_, _, _, _, _, e, p, _⟩ => by subst e; exact p
theorem wide_made : Made (2 ^ 10) fun c => ∀ (E : Library) β [Adaptive.Code.Fair G] δ φ B x e (r : Broadcast G) p d a b u w z, cnt x a → cnt e b →
    common β r u → privE p w → diths d z → Cost.Ex E δ (lowPort G β φ B ideal) (pair (pair (pair (pair a b) u) w) z) (wideStep ideal x e r p d) said c
      (2 ^ 45 + 2 ^ 42 + 2 ^ 33 + 2 * β + φ.move + φ.show + 2 * φ.ora) := by
  apply Exists.intro; refine ⟨fun E β _ δ φ B x e r p d a b u w z ha hb hu hw hz => ?_, ?_⟩
  · have : Has cnt x a := ⟨ha⟩
    have : Has cnt e b := ⟨hb⟩
    have : Has (common β) r u := ⟨hu⟩
    have : Has privE p w := ⟨hw⟩
    have : Has diths d z := ⟨hz⟩
    have := (flag_made ideal).spec E
    apply exLe
    · apply exIte inferInstance
      · intro _
        apply exBind (exLook ideal); intro _
        apply exBind (exReply ideal Ev.want Ev.want Ev.want Ev.want evBlank); intro y
        apply exBind (exLook ideal); intro _
        apply exIte inferInstance (fun _ => exPure Ev.want) fun _ => exMap (exWide Ev.want) fun _ => Ev.want
      · exact fun _ => exBind (exWide Ev.want) fun y => exReply ideal Ev.want Ev.want Ev.want Ev.want (ev_snd y.ok)
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev moved (π : ℕ) (φ : Fees) : ℕ := 178500000000000 + 465600 * π + φ.move + 319 * φ.show + 38760 * φ.sec + 2 * φ.ora
theorem evSide {E v c m} {x : ℕ ⊕ ℕ} (h : Ev E v x (either cnt cnt) c m) :
    Ev E v x (either (fun a w => cnt a w ∧ x.isLeft) fun a w => cnt a w ∧ ¬ x.isLeft) c m :=
  h.as fun _ p => by cases x <;> exact ⟨p.1, p.2, by simp⟩
def replied (l : Link G) (r : Broadcast G) (p : Private G) (e : ℕ) : Low G (Response G) :=
  ((others ideal l).mapM fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party) >>= fun named =>
  (if l.n = 2 ∧ ¬ ideal then l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow) else pure []) >>= fun d =>
  l.wide.elim (bare (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) 0))
    fun x => wideStep ideal x e r { p with named := (named.lookup ·) } (d.getD · 0)
theorem step_made : Made (2 ^ 19) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ B (l : Link G) r p w,
    vaultCall β (.step l r p) w → Cost.Ex E δ (lowPort G β φ B ideal) w (Vault.answer ideal (.step l r p)) said c (moved π φ) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ B l r p w hw => ?_, ?_⟩
  · obtain ⟨a, b, u, rfl, ha, hb, hp⟩ := hw
    have := L.large
    dsimp only [tuple, List.foldr]
    have : Has (link β) l a := ⟨ha⟩
    have : Has (common β) r b := ⟨hb⟩
    apply exLe
    · apply exAs (l.runBelow.elim (replied ideal l r p) fun e => bare (.next e r p))
      · rw [Vault.answer]
        cases l.runBelow
        · refine congrArg (Prog.bind _) (funext fun _ => ?_)
          dsimp only; split_ifs <;> cases l.wide <;> rfl
        · rfl
      apply Ex.caseSum (Sum.elim (replied ideal l r p) fun e => bare (.next e r p)) (evSide Ev.want)
      · intro e
        have : Has cnt e.a e.w := ⟨e.ok.1⟩
        rw [if_pos e.ok.2] at hp
        have : Has privE p u := ⟨hp⟩
        have (v c m) [h : Ev E v p privE c m] : Ev E v p.received (sides (mostly vals)) _ _ :=
          h.place 1 fun _ ⟨_, _, _, e, _, g, _⟩ => by subst e; exact g
        have (v c m) [h : Ev E v p privE c m] : Ev E v p.spoiled seatSet _ _ := h.place 2 fun _ ⟨_, _, _, e, _, _, g⟩ => by subst e; exact g
        dsimp only [Sum.elim_inl, replied]
        apply exBind (Ex.from (x := l) Ev.want fun a g => (named_made k ideal).spec E β π δ φ B l a g ((link_seat g).2 e.ok.2))
        intro x
        apply exBind (Ex.from (x := l) Ev.want ((dithers_made k ideal).spec E β π δ φ B l))
        intro d
        apply Ex.once (fun p => l.wide.elim (bare (.reply e.a r p (d.a.getD · 0) 0)) fun y => wideStep ideal y e.a r p (d.a.getD · 0))
          (evPriv ⟨_, _, (rfl : run E (.comp .snd .fst) _ = _), x.ok, le_rfl⟩ Ev.want Ev.want)
        intro q
        obtain ⟨D, hD⟩ : ∃ D, D = (d.a.getD · 0) := ⟨_, rfl⟩
        have : Has diths D d.w := ⟨hD ▸ d.ok⟩
        rw [← hD]
        apply Ex.caseOption (r := cnt) (Option.elim · _ _) Ev.want (exReply ideal Ev.want Ev.want Ev.want Ev.want evBlank)
        exact fun y => Ex.from (((((ev_snd y.ok).two (Ev.want (e := e.a))).two (Ev.want (e := r))).two (Ev.want (e := q.a))).two (Ev.want (e := D))) (by
          rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, p₁, p₂⟩, p₃⟩, p₄⟩, p₅⟩
          exact (wide_made ideal).spec E β δ φ B _ _ _ _ _ _ _ _ _ _ p₁ p₂ p₃ p₄ p₅)
      · intro e
        rw [if_neg e.ok.2] at hp
        have : Has priv p u := ⟨hp⟩
        exact exNext ideal (ev_snd e.ok.1) Ev.want Ev.want
    · norm_num [wd_eq, size_lit, moved]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Safe
