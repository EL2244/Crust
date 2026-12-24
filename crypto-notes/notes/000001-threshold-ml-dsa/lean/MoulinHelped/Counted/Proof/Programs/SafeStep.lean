import MoulinHelped.Counted.Proof.Programs.SafePads
import MoulinHelped.Counted.Proof.Programs.SafeShow
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Programs.Safe
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (ideal : Bool)

def others (l : Link G) : List (Party G) :=
  ((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ ideal ∨ j ∈ G.corrupt ∨ j ∈ l.apart)
theorem others_made : Made (2 ^ 12) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) a, link β l a → l.party ∈ seats l.task →
    Ev E a (others ideal l) (many (within l.task) 255) c (2 ^ 28 + 258 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l a ha hs => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have := (flag_made ideal).spec E
    have : Ev E a ((l.task.partyList ++ l.task.receiverList).erase l.party) (many seat 256) _ _ :=
      (Ev.want (e := (seats l.task, l.party)) (r := Cost.both (many seat 256) seat)).comp fun u p =>
        eraseList_made.spec G E ⟨_, u, p⟩ (nodup_seats (link_seat ha).1)
    refine (Ev.want (e := ((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ ideal ∨ j ∈ G.corrupt ∨ j ∈ l.apart))
      (r := many seat 256)).mono (fun _ p => (many_imp p fun x hx _ q =>
        ⟨q, List.mem_of_mem_erase (List.mem_of_mem_filter hx)⟩).le ((List.length_filter_le ..).trans (others_le (link_seat ha).1 hs))) (by norm_num only [wd_eq, size_lit, if_false, if_true]; omega)
  · exact Sized.out.trans (by decide +kernel)
def given : Cost.Rep (PairStreams × PairStreams) := fun y w => maybe arcs (some y) w
instance : Narrow' given (2 ^ 36 + 4) := ⟨fun y w h => Narrow'.out (r := maybe arcs) (some y) w h⟩
theorem named_made : Made (2 ^ 18 + 2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) a, link β l a → l.party ∈ seats l.task →
    Cost.Ex E δ (lowPort G β φ ideal) a ((others ideal l).mapM fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party)
           (fun x => fits (2 ^ 45) (table (maybe arcs)) (x.lookup ·)) c (139100000000000 + 368478 * π + 38760 * φ.sec) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l a ha hs => ?_, ?_⟩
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
theorem dithers_made : Made (2 ^ 14) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) a, link β l a →
    Cost.Ex E δ (lowPort G β φ ideal) a (if l.n = 2 ∧ ¬ ideal then l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow)
           else pure []) (fun d => diths (d.getD · 0)) c (2 ^ 28 + 192 * π + 64 * φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l a ha => ?_, ?_⟩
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
theorem wides_made : Made (2 ^ 8) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) a, link β l a →
    Cost.Ex E δ (lowPort G β φ ideal) a (if l.n = 23 ∧ l.task matches .keygen _ ∧ ¬ ideal then safely .wideMask else pure 0) vals c
           (2 ^ 10 + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l a ha => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have := (flag_made ideal).spec E
    apply exLe
    · apply exIte (Ev.test (p := l.n = 23 ∧ l.task.cap.1 = 0 ∧ ¬ ideal) inferInstance (by cases l.task <;> simp [Task.cap]))
      · exact fun _ => exSec 8 ((evTag 25).two evEnd) (by rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨rfl, by decide⟩)
      · exact fun _ => exPure ⟨num 0, 1, (rfl : run E (.num 0) _ = _),
          ⟨⟨fun _ => by rw [get_zero]; exact ⟨⟨rfl, by decide⟩, rfl, by decide⟩, by decide⟩, fun _ _ => rfl⟩, le_rfl⟩
    · norm_num [wd_eq, size_lit, secFee]; omega
  · exact Sized.out.trans (by decide +kernel)
section
variable {E : Library} {v : Val} {β : ℕ} {δ φ} {e : ℕ} {r : Broadcast G} {p : Private G} {c₁ c₂ c₃ c₄ c₅ : Code} {m₁ m₂ m₃ m₄ m₅ : ℕ} [Fair G]
omit [Fair G] in
theorem evPriv {x y z} (h₁ : Ev E v x (fits (2 ^ 45) (table (maybe arcs))) c₁ m₁) (h₂ : Ev E v y (sides (mostly vals)) c₂ m₂)
    (h₃ : Ev E v z seatSet c₃ m₃) : Ev E v (⟨x, y, z⟩ : Private G) privE (.pair c₁ (.pair c₂ (.pair c₃ (.num 0)))) (m₁ + (m₂ + (m₃ + 1 + 1) + 1) + 1) :=
  (h₁.two (h₂.two (h₃.two evEnd))).as (by rintro _ ⟨_, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, rfl⟩; exact ⟨_, _, _, rfl, q₁, q₂, q₃⟩)
theorem exReply {d y} (h₁ : Ev E v e cnt c₁ m₁) (h₂ : Ev E v r (common β) c₂ m₂) (h₃ : Ev E v p privE c₃ m₃) (h₄ : Ev E v d diths c₄ m₄)
    (h₅ : Ev E v y vals c₅ m₅) : Cost.Ex E δ (lowPort G β φ ideal) v (bare (.reply e r p d y)) said
      (sendCode 0 (.pair (.num 8) (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.pair c₅ (.num 0))))))))
      (m₁ + m₂ + m₃ + m₄ + m₅ + 2 ^ 45 + 2 ^ 42 + 2 ^ 32 + 2 * β + φ.move + 120) :=
  exLe (exBare (x := .reply e r p d y) 8 (2 ^ 45 + 2 ^ 42 + 2 ^ 32 + 2 * β) ((evTag 8).two (h₁.two (h₂.two (h₃.two (h₄.two (h₅.two evEnd)))))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, _, _, rfl, q₄, _, _, rfl, q₅, rfl⟩
    have := q₁.2; have := common_size q₂; have := privE_size q₃; have := q₄.1; have := q₅.1.2
    exact ⟨⟨_, _, _, _, _, rfl, q₁, q₂, q₃, fun _ => ⟨q₄, q₅⟩, by omega⟩, rfl, by norm_num only [Val.size, size_lit, Nat.size_zero] at *; omega⟩))
    (by norm_num only [size_lit, beneathPort, port]; omega)
theorem exNext (h₁ : Ev E v e cnt c₁ m₁) (h₂ : Ev E v r (common β) c₂ m₂) (h₃ : Ev E v p priv c₃ m₃) :
    Cost.Ex E δ (lowPort G β φ ideal) v (bare (.next e r p)) said (sendCode 0 (.pair (.num 9) (.pair c₁ (.pair c₂ (.pair c₃ (.num 0))))))
           (m₁ + m₂ + m₃ + 2 ^ 45 + 2 ^ 42 + 2 ^ 32 + 2 * β + φ.move + 120) :=
  exLe (exBare (x := .next e r p) 9 (2 ^ 45 + 2 ^ 42 + 2 ^ 32 + 2 * β) ((evTag 9).two (h₁.two (h₂.two (h₃.two evEnd)))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, rfl⟩
    have := q₁.2; have := common_size q₂; have := priv_size q₃
    exact ⟨⟨_, _, _, rfl, q₁, q₂, q₃⟩, rfl, by norm_num only [Val.size, size_lit, Nat.size_zero] at *; omega⟩))
    (by norm_num only [size_lit, beneathPort, port]; omega)
theorem exOnward {y} (h₁ : Ev E v e cnt c₁ m₁) (h₂ : Ev E v r (common β) c₂ m₂) (h₃ : Ev E v y vals c₃ m₃) :
    Cost.Ex E δ (lowPort G β φ ideal) v (bare (.fastNext e r y)) said (sendCode 0 (.pair (.num 29) (.pair c₁ (.pair c₂ (.pair c₃ (.num 0))))))
           (m₁ + m₂ + m₃ + 2 ^ 42 + 2 * β + φ.move + 120) :=
  exLe (exBare (x := .fastNext e r y) 29 (2 ^ 42 + 2 * β) ((evTag 29).two (h₁.two (h₂.two (h₃.two evEnd)))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, rfl⟩
    have := q₁.2; have := common_size q₂; have := q₃.1.2
    exact ⟨⟨_, _, _, rfl, q₁, q₂, q₃⟩, rfl, by norm_num [Val.size, size_lit] at *; omega⟩))
    (by norm_num [size_lit, beneathPort, port]; omega)
theorem exBrief {ts y x} (h₁ : Ev E v e cnt c₁ m₁) (h₂ : Ev E v ts (fits (16 * β) (many (sized 9) β)) c₂ m₂) (h₃ : Ev E v y (sized β) c₃ m₃)
    (h₄ : Ev E v x vals c₄ m₄) : Cost.Ex E δ (lowPort G β φ ideal) v (bare (.fastSign e ts y x)) (waved ts)
      (sendCode 0 (.pair (.num 28) (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.num 0))))))) (m₁ + m₂ + m₃ + m₄ + 2 ^ 31 + 17 * β + φ.move + 120) :=
  exLe (exBare (x := .fastSign e ts y x) 28 (2 ^ 31 + 17 * β) ((evTag 28).two (h₁.two (h₂.two (h₃.two (h₄.two evEnd))))) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, _, _, rfl, q₄, rfl⟩
    have := q₁.2; have := q₂.2; have := q₃.2; have := q₄.1.2
    exact ⟨⟨_, _, _, _, rfl, q₁, q₂, q₃, q₄⟩, rfl, by norm_num [Val.size, size_lit] at *; omega⟩))
    (by norm_num [size_lit, beneathPort, port]; omega)
end
theorem opens_made : Made (2 ^ 16 + 2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) e ts y w,
    vaultCall β (.fastSign l e ts y) w → Cost.Ex E δ (lowPort G β φ ideal) w (Vault.answer ideal (.fastSign l e ts y)) (waved ts) c
      (1350000000000 + 1939 * π + φ.move + 256 * φ.sec) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l e ts y w hw => ?_, ?_⟩
  · obtain ⟨a, _, rfl, ha, b, d, g, rfl, hb, hd, hg⟩ := hw
    have := L.large
    dsimp only [tuple, List.foldr]
    have : Has (link β) l a := ⟨ha⟩
    have : Has cnt e b := ⟨hb⟩
    have : Has (fits (16 * β) (many (sized 9) β)) ts d := ⟨hd⟩
    have : Has (sized β) y g := ⟨hg⟩
    apply exLe
    · apply exBind (Ex.from (x := l) Ev.want ((pads_made k ideal).spec E β π δ φ l))
      intro x
      exact exBrief ideal Ev.want Ev.want Ev.want (ev_snd x.ok)
    · norm_num [size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev moved (π : ℕ) (φ : Fees) : ℕ := 178800000000000 + 368700 * π + φ.move + 319 * φ.show + 38760 * φ.sec
def stepped (π : ℕ) (φ : Fees) (l : Link G) : ℕ :=
  if l.fast ∧ l.runBelow.isRight then 5760000000000 + 1930 * π + φ.move + 256 * φ.sec else moved π φ
theorem evSide {E v c m} {x : ℕ ⊕ ℕ} (h : Ev E v x (Cost.either cnt cnt) c m) :
    Ev E v x (Cost.either (fun a w => cnt a w ∧ x.isLeft) fun a w => cnt a w ∧ ¬ x.isLeft) c m :=
  h.as fun _ p => by cases x <;> exact ⟨p.1, p.2, by simp⟩
def replied (l : Link G) (r : Broadcast G) (p : Private G) (e : ℕ) : Low G (Response G) :=
  ((others ideal l).mapM fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party) >>= fun named =>
  (if l.n = 2 ∧ ¬ ideal then l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow) else pure []) >>= fun d =>
  (if l.n = 23 ∧ l.task matches .keygen _ ∧ ¬ ideal then safely .wideMask else pure 0) >>= fun v =>
  bare (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) v)
def onward (l : Link G) (r : Broadcast G) (p : Private G) (e : ℕ) : Low G (Response G) :=
  if l.fast then l.pads ideal >>= fun x => bare (.fastNext e r (x + l.extra)) else bare (.next e r p)
theorem step_made : Made (2 ^ 19) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) r p w,
    vaultCall β (.step l r p) w → Cost.Ex E δ (lowPort G β φ ideal) w (Vault.answer ideal (.step l r p)) said c (stepped π φ l + 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l r p w hw => ?_, ?_⟩
  · obtain ⟨a, b, u, y, rfl, ha, hb, hp, hy⟩ := hw
    have := L.large
    dsimp only [tuple, List.foldr]
    have : Has (link β) l a := ⟨ha⟩
    have : Has (common β) r b := ⟨hb⟩
    have Y : Ev E (pair (num 5) (pair a (pair b (pair u (pair y (num 0)))))) l.extra vals (placeCode 4) 9 := ⟨_, _, rfl, hy, le_rfl⟩
    apply exLe
    · apply exAs (l.runBelow.elim (replied ideal l r p) (onward ideal l r p))
      · rw [Vault.answer]
        cases l.runBelow
        · refine congrArg (Prog.bind _) (funext fun _ => ?_)
          dsimp only; split_ifs <;> first | rfl | exact (‹¬ (l.n = 23 ∧ _)› (by assumption)).elim
        · rfl
      apply Ex.caseSum (Sum.elim (replied ideal l r p) (onward ideal l r p)) (evSide Ev.want) (n' := stepped π φ l) (n'' := stepped π φ l + 2 ^ 9)
      · intro e
        rw [stepped, if_neg fun u => by have := e.ok.2; revert u this; cases l.runBelow <;> simp]
        have : Has cnt e.a e.w := ⟨e.ok.1⟩
        rw [if_pos e.ok.2] at hp
        have : Has privE p u := ⟨hp⟩
        have (v c m) [h : Ev E v p privE c m] : Ev E v p.received (sides (mostly vals)) _ _ :=
          h.place 1 fun _ ⟨_, _, _, e, _, g, _⟩ => by subst e; exact g
        have (v c m) [h : Ev E v p privE c m] : Ev E v p.spoiled seatSet _ _ := h.place 2 fun _ ⟨_, _, _, e, _, _, g⟩ => by subst e; exact g
        dsimp only [Sum.elim_inl, replied]
        apply exLe
        · apply exBind (Ex.from (x := l) Ev.want fun a g => (named_made k ideal).spec E β π δ φ l a g ((link_seat g).2 e.ok.2))
          intro x
          apply exBind (Ex.from (x := l) Ev.want ((dithers_made k ideal).spec E β π δ φ l))
          intro d
          apply exBind (Ex.from (x := l) Ev.want ((wides_made k ideal).spec E β π δ φ l))
          intro y
          exact exReply ideal Ev.want Ev.want (evPriv ⟨_, _, (rfl : run E (.comp .snd (.comp .fst .fst)) _ = _), x.ok, le_rfl⟩ Ev.want Ev.want)
            ⟨_, _, (rfl : run E (.comp .snd .fst) _ = _), d.ok, le_rfl⟩ (ev_snd y.ok)
        · norm_num [wd_eq, size_lit, moved]; omega
      · intro e
        rw [if_neg e.ok.2] at hp
        have : Has priv p u := ⟨hp⟩
        have : Has cnt e.a e.w := ⟨e.ok.1⟩
        dsimp only [Sum.elim_inr, onward]
        have s : l.runBelow.isRight := by have := e.ok.2; revert this; cases l.runBelow <;> simp
        refine exLe (exIte (m := stepped π φ l) (m' := stepped π φ l) inferInstance (fun g => exLe (exBind (Ex.from (x := l) Ev.want
          ((pads_made k ideal).spec E β π δ φ l)) fun x => exOnward ideal Ev.want Ev.want
            (have := Y.inRound (s := e.w) |>.inRound (s := x.w); have : Has vals x.a x.w := ⟨x.ok⟩; ev_into (e := x.a + l.extra))) ?_)
          fun g => exLe (exNext ideal (ev_snd e.ok.1) Ev.want Ev.want) ?_) (by norm_num [wd_eq, size_lit]; omega)
        · rw [stepped, if_pos ⟨g, s⟩]; norm_num [wd_eq, size_lit]; omega
        · rw [stepped, if_neg fun u => g u.1]; norm_num [wd_eq, size_lit, moved]; omega
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Safe
