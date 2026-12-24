import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.Plan
import MoulinMajority.Counted.Proof.Programs.SafeBase
import MoulinMajority.Counted.Proof.Programs.SeatCode
open Cost MoulinMajority.ManyKeys
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 100000
namespace MoulinMajority.Counted.Programs.Safe
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
open MoulinMajority.ManyKeys (toMany)
variable {G : Setup} (k : Kit G)

def found (l : List (Party G × Bytes × Bytes)) (x : Party G × Bytes) : Option Bytes :=
  (l.find? fun y => y.1 = x.1 ∧ y.2.1 = x.2).map (·.2.2)
theorem found_append (l : List (Party G × Bytes × Bytes)) (h : Party G) (ct y : Bytes) :
    found (l ++ [(h, ct, y)]) = Function.update (found l) (h, ct) (some ((found l (h, ct)).getD y)) := by
  funext x
  simp only [found, List.find?_append, Function.update_apply]
  split_ifs with e
  · subst e; cases l.find? fun y => y.1 = h ∧ y.2.1 = ct <;> simp
  · have : ¬ (h = x.1 ∧ ct = x.2) := fun g => e (Prod.ext g.1.symm g.2.symm)
    simp [this]
abbrev ringParts : Cost.Rep ((Party G → Dig) × (Party G × Bytes → Option Bytes)) := Cost.both (table (sized 514)) (table (maybe (sized 520)))
def rings : Cost.Rep (KemState G) := fun s => ringParts (s.1, found s.2)
abbrev manyPort (E : Library) (f : ℕ) := atop E (.top (Ask.Reply (ι := ManyKeys.Hosts k)) (2 ^ 14) fun _ => f)
theorem coins_held {o : Option (Bytes × Coins)} {w : Val} (h : sized (2 ^ 14) o w) : maybe (Cost.both (sized (2 ^ 14)) (sized 258)) o w :=
  Sub.out (r := maybe (Cost.both (sized (2 ^ 14)) (sized (2 ^ 14)))) _ _
    (Sub.out (r := maybe (sized (2 ^ 14))) _ _ (Sub.out (r := sized (2 ^ 14)) _ _ h))
theorem many_enc : Made (2 ^ 10) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ f h s w t, sized 257 h w → rings s t →
    Cost.Ex E δ (manyPort k E f) (pair w t) ((toMany k).host (.enc h) s) (Cost.both (maybe (Cost.both (sized (2 ^ 14)) (sized 520))) rings) c
           (2 ^ 18 + π + f) := by
  apply Exists.intro; refine ⟨fun E β π _ δ f h s w t hw ht => ?_, ?_⟩
  · have : Has (sized 257) h w := ⟨hw⟩
    obtain ⟨z, hz⟩ : ∃ z, z = (s.1, found s.2) := ⟨_, rfl⟩
    have : Has ringParts z t := ⟨hz ▸ ht⟩
    dsimp only [toMany]
    apply exLe
    · apply exDite inferInstance
      · intro e
        apply onAsk (asked (y := ((0 : ℕ), h)) (s := 259) (f := f + 70) Ev.wantCode fun _ u => ⟨congrArg Sum.inl u.1, u.2, le_rfl⟩)
        intro r
        apply exRet
        apply Ev.caseOption (r := Cost.both (sized (2 ^ 14)) (sized 258)) (fun r : Option (Bytes × Coins) =>
          (r.map fun x => (x.1, List.ofFn x.2), s.1, s.2 ++ (r.map fun x => (x.1, List.ofFn x.2)).toList.map (h, ·)))
          ((ev_snd r.ok).as fun _ => coins_held)
        · exact evAs ((none : Option (Bytes × Bytes)), z) fun _ u => ⟨u.1, by simpa [rings, hz] using u.2⟩
        · intro y
          refine evAs (some (y.a.1, List.ofFn y.a.2), z.1,
            Function.update z.2 (h, y.a.1) (some ((z.2 (h, y.a.1)).getD (List.ofFn y.a.2)))) fun _ u => ⟨Sub.out _ _ u.1, ?_⟩
          simp only [rings, Option.map_some, Option.toList_some, List.map_cons, List.map_nil, found_append]
          subst hz; exact u.2
      · exact fun _ => exPure (evAs ((none : Option (Bytes × Bytes)), z) fun _ u => ⟨u.1, by subst hz; exact u.2⟩)
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem found_none {l : List (Party G × Bytes × Bytes)} {h : Party G} {ct : Bytes} :
    found l (h, ct) = none ↔ ∀ x ∈ l, ¬ (x.1 = h ∧ x.2.1 = ct) := by simp [found]
theorem zeros : le 32 0 = List.ofFn (0 : Coins) := by decide +kernel
theorem filter_true {α : Type} (o : Option α) : (o.filter fun _ => true) = o := by cases o <;> rfl
theorem many_dec : Made (2 ^ 10) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ f h ct s w u t, sized 257 h w →
    sized (2 ^ 14) ct u → rings s t → Cost.Ex E δ (manyPort k E f) (pair (pair w u) t) ((toMany k).host (.dec h ct) s)
      (Cost.both (Cost.both (sized 520) (sized 2)) rings) c (2 ^ 18 + 3 * π + f) := by
  apply Exists.intro; refine ⟨fun E β π L δ f h ct s w u t hw hu ht => ?_, ?_⟩
  · have : Has (sized 257) h w := ⟨hw⟩
    have : Has (sized (2 ^ 14)) ct u := ⟨hu⟩
    obtain ⟨z, hz⟩ : ∃ z, z = (s.1, found s.2) := ⟨_, rfl⟩
    have : Has ringParts z t := ⟨hz ▸ ht⟩
    dsimp only [toMany]
    apply exLe
    · apply exDite (Ev.test (p := k.host h = h ∧ z.2 (h, ct) = none) inferInstance (by rw [hz, found_none]))
      · intro e
        apply onAsk (asked (y := ((1 : ℕ), h, ct)) (s := 2 ^ 14 + 300) (f := f + 70) Ev.wantCode
          fun _ u => ⟨congrArg Sum.inl u.1, u.2.trans (by norm_num), le_rfl⟩)
        intro r
        apply exRet
        apply Ev.caseOption (r := sized 258) (fun r : Option Coins => ((List.ofFn (r.getD 0), false), s))
          ((ev_snd r.ok).as fun _ u => Sub.out (r := maybe (sized (2 ^ 14))) _ _ (Sub.out (r := sized (2 ^ 14)) _ _ u))
        · exact evAs ((le 32 0, false), z) fun _ u => ⟨⟨zeros ▸ sized_le (by decide) u.1.1, u.1.2⟩, by subst hz; exact u.2⟩
        · exact fun y => evAs ((List.ofFn y.a, false), z) fun _ u => ⟨⟨sized_le (by decide) u.1.1, u.1.2⟩, by subst hz; exact u.2⟩
      · intro e
        apply exPure
        have D := ev_dec (E := E) (v := pair (pair w u) t) (y := (k.K.gen (z.1 h)).2) (ct := ct)
          (ev_key (b := 2 ^ 17) Ev.want (L.short _).2) Ev.want
        exact evAs (((z.2 (h, ct)).getD (List.ofFn (k.K.dec (k.K.gen (z.1 h)).2 ct)), (z.2 (h, ct)).isSome), z) fun _ u => by
          subst hz
          refine ⟨⟨?_, ?_⟩, u.2⟩
          · rw [filter_true]; exact sized_le (by decide) u.1.1
          · exact Option.isSome_map ▸ u.1.2
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem seats_made (G : Setup) : Made 258 fun c => ∀ E v, G.n < 2 ^ 256 → Ev E v G.n (upto G.n) c 258 :=
  ⟨.num (G.n % 2 ^ 256), fun E v h => by
    rw [Nat.mod_eq_of_lt h]; exact ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (size_le_of_lt h).trans (by decide)⟩,
    (size_le_of_lt (Nat.mod_lt _ (by positivity))).trans (by decide)⟩
scoped instance {E v} [h : Fair G] : Up E v G.n G.n (seats_made G).code 258 := ⟨(seats_made G).spec E v h.seats⟩
theorem seedKeys_made : Made (2 ^ 11) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (Q : Type) (R : Q → Type) (J : Port Q R) δ v,
    Cost.Ex E δ J v ((fun x : Party G → Dig => (fun h => (k.K.gen (x h)).1, x)) <$> sample (unif _))
           (Cost.both (table (sized 32770)) (table (sized 514))) c ((2 ^ 14 + π) * (G.n + 1)) := by
  apply Exists.intro; refine ⟨fun E β π L Q R J δ v => ?_, ?_⟩
  · apply exLe
    · apply exMap (r := table (sized 514)) inferInstance
      exact fun z => (Ev.want (r := Cost.both (table (sized (2 ^ 17))) (table (sized 514)))).as fun _ p =>
        ⟨fun i => (p.1 i).1 ▸ sized_pack.2 ⟨rfl, by have := (L.short (z.a i)).1; dsimp only; omega⟩, p.2⟩
    · have := Nat.mul_le_mul_left G.n (Nat.size_le.2 (seats_lt (E := E)))
      norm_num [wd_eq, size_lit]; nlinarith
  · exact Sized.out.trans (by decide +kernel)
theorem first_made : Made (2 ^ 11) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (Q : Type) (R : Q → Type) (J : Port Q R) δ v,
    Cost.Ex E δ J v ((fun x : Party G → Dig => (fun h => (k.K.gen (x h)).1, x)) <$> sample (unif _))
           (Cost.both (table (sized (2 ^ 17))) (table (sized 514))) c ((2 ^ 14 + π) * (G.n + 1)) :=
  ⟨(seedKeys_made k).code, fun E β π _ Q R J δ v => ((seedKeys_made k).spec E β π Q R J δ v).mono
    (fun _ _ p => ⟨fun i => sized_le (by decide) (p.1 i), p.2⟩) le_rfl, Sized.out⟩
theorem many_first : Made (2 ^ 12) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ f (y : ManyKeys.Hosts k → Bytes) w, w = code y →
    (∀ h, (y h).length ≤ 4096) → Cost.Ex E δ (manyPort k E f) w ((toMany k).first y) (Cost.both hostKeys rings) c ((2 ^ 16 + 4 * π) * (G.n + 1)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f y w hw hy => ?_, ?_⟩
  · obtain ⟨Y, hY⟩ : ∃ Y : Party G → Bytes, Y = fun h => if e : k.host h = h then y ⟨h, e⟩ else [] := ⟨_, rfl⟩
    have : Has hostKeys Y w := ⟨⟨fun h => code (Y h), hw.trans (hY ▸ code_listed _), fun h => sized_pack.2 ⟨rfl, by
      subst hY; dsimp only; split_ifs with e
      exacts [by have := hy ⟨h, e⟩; omega, by simp]⟩⟩⟩
    apply exLe
    · apply exAs ((fun x : (Party G → Bytes) × (Party G → Dig) => (fun h => if e : k.host h = h then y ⟨h, e⟩ else x.1 h, x.2, [])) <$>
        (fun x : Party G → Dig => (fun h => (k.K.gen (x h)).1, x)) <$> sample (unif _)) rfl
      apply exMap ((first_made k).spec E β π _ _ _ δ w)
      intro z
      apply Ev.keep (Ev.load (f := Y) (r := sized (2 ^ 17)) inferInstance fun x => ev_id x.ok)
      intro u hu
      have : Has (table (sized (2 ^ 17))) Y u := ⟨hu⟩
      have K := Ev.unload (E := E) (v := pair (pair w z.w) u) (f := fun h => if k.host h = h then Y h else z.a.1 h)
        (r := sized (2 ^ 17)) (evTab fun _ => evIte inferInstance (fun _ => Ev.want) fun _ => Ev.want)
      refine (K.two (Ev.want (e := (z.a.2, fun _ : Party G × Bytes => (none : Option Bytes))) (r := ringParts))).as
        fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨?_, p'⟩
      convert p using 1
      · subst hY; funext h; dsimp only; split_ifs <;> rfl
      · rfl
    · have := Nat.mul_le_mul_left G.n (Nat.size_le.2 (seats_lt (E := E)))
      norm_num [wd_eq, size_lit]; nlinarith
  · exact Sized.out.trans (by decide +kernel)
theorem many_cert : ManyCert k (2 ^ 16) ⟨2 ^ 16, 4, 0, 0, 0, 0⟩ ⟨2 ^ 20, 4, 1, 0, 0, 0⟩ := by
  refine ⟨⟨(many_first k).code, .num 0, Cost.pick (.comp .fst .fst) [.num 0, .comp (many_enc k).code (.pair (.comp .snd .fst) .snd),
    .comp (many_dec k).code (.pair (.pair (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .snd (.comp .snd .fst)))) .snd)] 0, .fst⟩,
    ?_, fun E β π _ δ _ φ N u _ => ⟨_, certTo (fun _ => rings) (fun y w h => ?_) (fun _ _ _ _ => nofun) ?_ fun _ _ _ _ => passed⟩⟩
  · simp only [Reduction.size]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · exact exLe ((many_first k).spec E β π δ _ y w h.1 h.2) (by simp [Price.at])
  · rintro j - (h | ⟨h, ct⟩) v s t - ⟨_, ⟨⟩, hv, -⟩ hs
    · subst hv
      exact exLe (Ex.pick (k := 1) rfl rfl (((many_enc k).spec E β π δ _ h s _ t (seat_sized (E := E) h) hs).after rfl))
        (by simp [Price.at, ringPort, port]; omega)
    · obtain ⟨a, rfl, ha⟩ := hv
      exact exLe (Ex.pick (k := 2) rfl rfl (((many_dec k).spec E β π δ _ h ct s _ a t (seat_sized (E := E) h) ha hs).after rfl))
        (by norm_num [Price.at, ringPort, port, size_lit]; omega)
end MoulinMajority.Counted.Programs.Safe
