-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireLink`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WirePacked
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Adaptive.Code (eraseList_made nodup_seats)
export MoulinMajority.Counted.Programs (Le call1 ev_pair form hefty named picked)
namespace Ev
export MoulinMajority.Counted.Programs.Ev (join)
end Ev
namespace Wire
export MoulinMajority.Counted.Programs.Wire (tupCons tupNil)
end Wire
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} (k : Kit G) {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' β π : ℕ} {l : Link G}

theorem dig_le {y : Bytes} (h : dig y w) : y.length ≤ 64 := by have := (sized_pack.1 h).2; omega
theorem trim_makes : Makes k (2 ^ 13) (fun β => such (Cost.both (task (G := G)) (wl β)) fun x => x.2.runBelow.isLeft → x.2.party ∈ seats x.1)
    (fun x => { x.2 with task := x.1 }) (fun β _ => link β) ⟨2 ^ 20, 0, 0, 2, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have K := evOnList (E := E) (v := w) (L := seats x.1) (f := x.2.keys) (r := cnt) inferInstance fun z _ => Ev.want
    apply Ev.le
    · refine (tupCons (x := x.2.party) (r := seat) Ev.want (tupCons (x := x.1) (r := task) Ev.want (tupCons (x := x.2.runBelow) (r := spot) Ev.want
        (tupCons K (tupCons (x := x.2.sid) (r := dig) Ev.want (tupCons (x := x.2.ditherSalt) (r := dig) Ev.want
        (tupCons (x := x.2.seeds) (r := many cnt 64) Ev.want (tupCons (x := x.2.runs) (r := fits (2 ^ 20) (table cnt)) Ev.want
        (tupCons (x := x.2.apart) (r := many cnt 768) Ev.want (tupCons (x := x.2.n) (r := cnt) Ev.want
        (tupCons (x := x.2.audited) (r := picked) Ev.want (tupCons (x := x.2.first) (r := cnt) Ev.want
        (tupCons (x := x.2.wide) (r := maybe cnt) Ev.want tupNil))))))))))))).as ?_
      rintro _ ⟨_, _, rfl, ⟨rfl, -⟩, _, _, rfl, u1, _, _, rfl, u2, _, _, rfl, u3, _, _, rfl, u4, _, _, rfl, u5, _, _, rfl, u6,
        _, _, rfl, u7, _, _, rfl, u8, _, _, rfl, u9, _, _, rfl, ⟨rfl, u10⟩, _, _, rfl, u11, _, _, rfl, u12, rfl⟩
      have := Narrow'.out _ _ u6; have := Narrow'.out _ _ u8; have := u3.1; have := Narrow'.out _ _ u12
      exact ⟨_, _, _, _, _, _, _, _, _, by rw [u4.1, u5.1]; rfl, u1, h.2, u2, ⟨fun j e => (u3.2 j).1 e, by omega⟩, ⟨dig_le u4, dig_le u5⟩,
        ⟨u6, by omega⟩, u7, ⟨u8, by omega⟩, u9, u10, u11, u12, by omega⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem others_makes : Makes k (2 ^ 12) (fun β => wl (G := G) β) Link.others (fun _ _ => many seat 256) ⟨2 ^ 19, 0, 0, 2, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    exact ((Ev.want (e := (seats x.task, x.party)) (r := Cost.both (many seat 256) seat)).comp
      fun u p => eraseList_made.spec G E ⟨_, u, p⟩ (nodup_seats (wl.fine h).ok)).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem fields_makes : Makes k (2 ^ 17) (fun β => wl (G := G) β) Link.fields (fun _ _ => fields) ⟨2 ^ 19, 0, 0, 8, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · unfold Link.fields; exact Ev.into' inferInstance
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ends_makes : Makes k (2 ^ 13) (fun β => Cost.both (wl (G := G) β) (cnt (α := Party G))) (fun x => x.1.ends x.2) (fun _ _ => many cnt 2)
    ⟨2 ^ 21, 0, 0, 4, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · unfold Link.ends; exact Ev.into' inferInstance
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem tagged_makes : Makes k (2 ^ 15) (fun β => Cost.both (wl (G := G) β) (Cost.both named (Cost.both (cnt (α := Party G)) (Cost.both (cnt (α := Party G))
    (sized (α := Bytes) (2 ^ 28)))))) (fun x => x.1.tagged x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun β _ => parts β) ⟨2 ^ 22, 0, 0, 6, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · unfold Link.tagged; exact evParts (bitsWide E (by decide +kernel))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {k} [L : Lends E G k β π]
theorem evTrim (h : Ev E v l (wl β) c m) : Ev E v l (link β) (.comp (trim_makes k).code (.pair (.comp (placeCode 1) c) c))
    (m + 4 + m + 1 + Poly.pure ⟨2 ^ 20, 0, 0, 2, 0, 0, 0, 0⟩ β π + 1) :=
  (trim_makes k).call (x := (l.task, l)) (evSuch (h.fact fun _ u => u.2.early) (evBoth inferInstance h))
instance [h : Ev E v l (wl β) c m] : Ev E v l.others (many seat 256) (.comp (others_makes k).code c) (m + Poly.pure ⟨2 ^ 19, 0, 0, 2, 0, 0, 0, 0⟩ β π + 1) :=
  (others_makes k).call h
instance [h : Ev E v l (wl β) c m] : Ev E v l.fields fields (.comp (fields_makes k).code c) (m + Poly.pure ⟨2 ^ 19, 0, 0, 8, 0, 0, 0, 0⟩ β π + 1) :=
  (fields_makes k).call h
instance {j : Party G} [h : Want E v (l, j) (Cost.both (wl β) cnt) c m] : Ev E v (l.ends j) (many cnt 2) (.comp (ends_makes k).code c)
    (m + Poly.pure ⟨2 ^ 21, 0, 0, 4, 0, 0, 0, 0⟩ β π + 1) := (ends_makes k).call (x := (l, j)) h.out
instance {s : String} {i j : Party G} {y : Bytes} [h : Want E v (l, s, i, j, y) (Cost.both (wl β) (Cost.both named (Cost.both cnt (Cost.both cnt (sized (2 ^ 28)))))) c m] :
    Ev E v (l.tagged s i j y) (parts β) (.comp (tagged_makes k).code c) (m + Poly.pure ⟨2 ^ 22, 0, 0, 6, 0, 0, 0, 0⟩ β π + 1) :=
  (tagged_makes k).call (x := (l, s, i, j, y)) h.out
omit L
instance (priority := 100) {X : Type} [Data X] {x : X} [h : WantCode E v x a c m] [e : Le a b] : Ev E v x (sized b) c m := h.out.within e.out

def shows (l : Link G) (b : Message G) : W G Bytes :=
  if l.n = 0 then List.flatten <$> l.seeds.zipIdx.mapM fun x => down (.sec (.commitHash x.1 false [l.nonce, le 2 (l.task.number l.party), le 2 x.2]))
  else if l.n = 1 then List.flatten <$> (l.task.partners l.party).mapM fun j =>
    down (.sec (.commitHash (l.runs j) true (l.sid :: (l.ends j).map fun i => le 2 (l.task.number i))))
  else down (.audit l b)
def dealt (L : List (Party G)) (f : Form) (x : Party G → Vals) : Bytes := L.flatMap fun j => pack f (x j)
theorem dealt_made : Made (2 ^ 15) fun g => ∀ (G : Setup) E (z : Held (Cost.both (seatList (G := G)) (Cost.both (hefty 74) (table vals)))),
    Ev E z.w (dealt z.a.1 z.a.2.1 z.a.2.2) (sized (2 ^ 34)) g (2 ^ 44 + 2 ^ 42 + 2 ^ 40 + 2 ^ 39) := ⟨_, fun G E z => by
  have P := fun j : Held (cnt (α := Party G)) => (inferInstance : Ev E (pair z.w j.w) (pack z.a.2.1 (z.a.2.2 j.a)) (sized _) _ _)
  rw [dealt, List.flatMap_def]
  exact (Ev.within (Ev.join inferInstance) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {L : List (Party G)} {t : Task G} {d : Bool} {x : Party G → Vals} [h : Ev E v L seatList c m]
    [g : Ev E v t task c' m'] [h' : Ev E v (dealForm t d) form c'' m''] {c₃ m₃} [h'' : Ev E v x (table vals) c₃ m₃] :
    Ev E v (dealt L (dealForm t d) x) (sized (2 ^ 34)) (.comp dealt_made.code (.pair c (.pair c'' c₃)))
      (m + (m'' + m₃ + 1) + 1 + (2 ^ 44 + 2 ^ 42 + 2 ^ 40 + 2 ^ 39) + 1) :=
  call1 (f := fun y : _ × _ × _ => dealt y.1 y.2.1 y.2.2) (dealt_made.spec G E) (ev_pair h (ev_pair (evHefty h' (heft_deal g.ok d)) h''))
def plain (l : Link G) (b : Message G) (f : Field G) : Bytes := let p := fieldParts f
  if p.1 = 0 then l.nonce else if p.1 = 1 then (f.targets l.task l.party).flatMap fun j => (l.sent j).1
  else if p.1 = 2 then dealt (f.targets l.task l.party) (dealForm l.task p.2.2.2.2.2.2.2) (b.deal p.2.2.2.2.2.2.2)
  else if p.1 = 3 then pack p.2.2.2.1 b.sum else if p.1 = 6 ∨ p.1 = 7 then pack p.2.2.2.1 b.toCoordinator
  else if p.1 = 11 then (packs l.task l.party p.2.2.2.2.2.2.1 b).flatten else pack (f.entry l.task l.party) (b.entry l.party)
theorem entry_eq (l : Link G) (b : Message G) (f : Field G) :
    l.entry b f = if (fieldParts f).1 = 8 then shows l b else pure (plain l b f) := by
  cases f <;> first | rfl | exact congrArg pure (packs_flatten b).symm | skip
  rcases l with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _ | _ | n⟩ <;> rfl
abbrev long' : Cost.Rep Bytes := sized (3 * 2 ^ 34 + 2)
variable (k)
theorem plain_makes : Makes k (2 ^ 18 + 2 ^ 16) (fun β => Cost.both (wl (G := G) β) (Cost.both (body (G := G)) (field (G := G)))) (fun x => plain x.1 x.2.1 x.2.2)
    (fun _ _ => long') ⟨11 * 2 ^ 41, 0, 0, 12, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · unfold plain; exact Ev.into' inferInstance
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem shows_does : DoesShow k (2 ^ 16 + 2 ^ 12) (fun β => Cost.both (wl (G := G) β) (body (G := G))) (fun x => shows x.1 x.2) (fun _ _ => long')
    ⟨17 * 2 ^ 37, 2 ^ 11, 0, 17 * 2 ^ 7, 0, 0, 2 ^ 8, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · unfold shows
      apply wIte Ev.wantCode
      · intro _; apply wMap
        · apply wAll; · infer_instance
          intro z _; apply wBrief
          exacts [Ev.want, Ev.want, evParts (bitsBig E (by decide +kernel))]
        · exact fun z => Ev.within Ev.wantCode (by decide +kernel)
      intro _; apply wIte Ev.wantCode
      · intro _; apply wMap
        · apply wAll; · infer_instance
          intro z _
          have := evStrings (E := E) (v := pair w z.w) (l := (x.1.ends z.a).map fun i => le 2 (x.1.task.number i)) inferInstance
          apply wBrief
          exacts [Ev.want, Ev.want, evParts (bitsBig E (by decide +kernel))]
        · exact fun z => Ev.within Ev.wantCode (by decide +kernel)
      · exact fun _ => wMono (wAudit (evTrim Ev.want) Ev.want) (fun _ _ => sized_le (by decide)) fun _ _ => id
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {k}
theorem evPlain [Lends E G k β π] {b : Message G} {f} [h : Want E v (l, b, f) (Cost.both (wl β) (Cost.both body field)) c m] : Ev E v (plain l b f) long'
    (.comp (plain_makes k).code c) (m + Poly.pure ⟨11 * 2 ^ 41, 0, 0, 12, 0, 0, 0, 0⟩ β π + 1) := (plain_makes k).call (x := (l, b, f)) h.out

def tags (l : Link G) (f : Field G) (x : Bytes) (y : Party G → Bytes) : W G Bytes := (fun z => x ++ z.flatten) <$>
  (f.targets l.task l.party).mapM fun j => down (.sec (.tag (l.keys j) (l.tagged (fieldParts f).2.2.2.2.2.1 l.party j (y j))))
def tagged (l : Link G) (b : Message G) (f : Field G) (x : Bytes) : W G Bytes :=
  if (fieldParts f).1 = 5 then tags l f x fun _ => x
  else if (fieldParts f).1 = 6 then tags l f x fun j => pack (f.piece l.task).1 (b.entry j) else pure x
theorem message_eq (l : Link G) (b : Message G) : l.message b = List.flatten <$> (l.fields.filter fun f => l.party ∈ f.senders l.task).mapM fun f =>
    if (fieldParts f).1 = 8 then shows l b else tagged l b f (plain l b f) := by
  unfold Link.message; congr 2; funext f; rw [entry_eq]
  cases f <;> first | rfl | exact bind_pure _
abbrev out : Cost.Rep Bytes := sized (7 * 2 ^ 35)
abbrev showsCost : Poly := ⟨17 * 2 ^ 37 + 64, 2 ^ 11, 0, 17 * 2 ^ 7, 0, 0, 256, 0⟩
theorem sum_octets (n : ℕ) : ∀ F : List (Field G), (F.map fun f => if octets f then n else 0).sum = F.countP octets * n
  | [] => by simp
  | f :: F => by rw [List.map_cons, List.sum_cons, sum_octets n F, List.countP_cons]; split_ifs <;> ring
theorem octets_iff {f : Field G} : (fieldParts f).1 = 8 ↔ octets f := by cases f <;> simp [fieldParts, octets]
theorem most_le {u n : ℕ} : a + 2 + max u n + 1 ≤ a + 3 + n + u := by omega
variable (k)
theorem tagged_does : Does k (2 ^ 19 + 2 ^ 18) (fun β => such (Cost.both (wl (G := G) β) (Cost.both (body (G := G)) (field (G := G)))) fun x => Neat x.1.task x.2.2)
    (fun x => tagged x.1 x.2.1 x.2.2 (plain x.1 x.2.1 x.2.2)) (fun _ _ => sized (3 * 2 ^ 34 + 2 ^ 18)) ⟨3 * 2 ^ 43, 2 ^ 11, 0, 21 * 2 ^ 7, 0, 0, 2 ^ 8, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    apply wLe
    · apply wOnce (tagged x.1 x.2.1 x.2.2) evPlain
      intro y e; unfold tagged
      apply wIte Ev.wantCode
      · intro g; unfold tags; apply wMap
        · apply wAll; · infer_instance
          intro z _
          have : Ev E (pair (pair w y.w) z.w) y.a (sized (2 ^ 28)) _ _ := evShort Ev.wantCode (by
            obtain ⟨_, u⟩ := Ev.held (inferInstance : Ev E w (x.2.2.entry x.1.task x.1.party) form _ _)
            have := pack_bits u.2 (x.2.1.entry x.1.party)
            rw [e, plain]; simp only [g]; norm_num at this ⊢; omega)
          apply wTag <;> exact Ev.want
        · exact fun z => Ev.within Ev.wantCode (by decide +kernel)
      intro _; apply wIte Ev.wantCode
      · intro g; unfold tags; apply wMap
        · apply wAll; · infer_instance
          intro z _
          have := evHefty (inferInstance : Ev E (pair (pair w y.w) z.w) (x.2.2.piece x.1.task).1 form _ _) (heft_spread h.2 g)
          have : Ev E (pair (pair w y.w) z.w) (pack (x.2.2.piece x.1.task).1 (x.2.1.entry z.a)) (sized (2 ^ 28)) _ _ :=
            Ev.within inferInstance (by decide)
          apply wTag <;> exact Ev.want
        · exact fun z => Ev.within Ev.wantCode (by decide +kernel)
      · exact fun _ => wPure Ev.want
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem message_does : DoesShow k (2 ^ 20) (fun β => Cost.both (wl (G := G) β) (body (G := G))) (fun x => x.1.message x.2) (fun _ _ => out)
    ⟨25 * 2 ^ 42, 5 * 2 ^ 11, 0, 13 * 2 ^ 10, 0, 0, 5 * 2 ^ 8, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · beta_reduce; rw [message_eq]; apply wMap
      · apply wPaid (fun f => if octets f then showsCost.at β π φ + φ.show else 0); · infer_instance
        intro z e
        apply wLe
        · apply wIte Ev.wantCode
          · intro g
            exact wLe (n' := if octets z.a then showsCost.at β π φ + φ.show else 0) (wMono ((shows_does k).call (x := x) Ev.want)
              (fun _ _ => sized_le (b := 3 * 2 ^ 34 + 2 ^ 18) (by decide)) fun _ _ => id) (by rw [if_pos (octets_iff.1 g)]; exact paidShow E (by decide +kernel))
          · exact fun _ => (tagged_does k).call (x := (x.1, x.2, z.a))
              (evSuch ((neat_fields (wl.fine h.1)).1 _ (List.mem_of_mem_filter e)) Ev.want)
        · exact most_le
      · exact fun z => Ev.within Ev.wantCode (by decide +kernel)
    · rw [sum_octets]
      refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
        ((List.filter_sublist.countP_le).trans (neat_fields (wl.fine h.1)).2.2.1)) _) _) _).trans ?_
      rw [one_mul]; exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
