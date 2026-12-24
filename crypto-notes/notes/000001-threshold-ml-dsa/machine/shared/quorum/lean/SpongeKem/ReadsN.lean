import SpongeKem.ReadsSim
import Model.AK.Stmt
import Model.SK.Lift
/-! Names and stores over K as such over the other KEM, and the two stores with another function for ciphertexts to claimed keys. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1} (Z : Alt K)

mutual
def tN : KN K → KN Z.kem
  | .val v => .val v | .base n => .base n | .hedge p => .hedge p | .der k c => .der (tN k) (tK Z c)
  | .pair a b i j cx lo hi => .pair (tN a) (tN b) i j cx lo hi | .vk th i w ids l => .vk th i w ids (tNs l)
def tNs : List (KN K) → List (KN Z.kem) | [] => [] | n :: l => tN n :: tNs l
end
def tG (x : KN K × KCall K) : KN Z.kem × KCall Z.kem := (tN Z x.1, tK Z x.2)
def tPend (e : Pend K) : Pend Z.kem := ⟨tN Z e.sk, e.m, e.hs.map (tN Z), e.z, e.c⟩
def tI (s : ISt K) : ISt Z.kem :=
  { τ := s.τ, ro := tT (tC Z) id s.ro, names := s.names.map (tN Z)
    encs := tT (fun x => ((tN Z x.1.1, x.1.2), x.2)) (fun y => (y.1, tN Z y.2)) s.encs, made := s.made.map fun x => (x.1, x.2.1, tN Z x.2.2)
    decd := s.decd, priv := tT (tG Z) id s.priv, pend := s.pend.map (tPend Z), opened := tT (tN Z) id s.opened
    link := tT (tN Z) (fun y => (tN Z y.1, y.2)) s.link, seen := s.seen, early := tT (tG Z) id s.early }
def fA : BA K → BA Z.kem
  | .y y => .y y | .big b => .big b | .ek e => .ek e | .ct c h => .ct c h | .h h => .h h | .bit b => .bit b | .bytes c => .bytes c
def fAA : BAA K → BAA Z.kem | .a x => .a (fA Z x) | .adv b h => .adv b h | .opened e x y => .opened e x y | .halt => .halt
def tKQ : KemQ K.toKem → KemQ Z.kem.toKem | .ek p => .ek p | .enc p => .enc p | .dec p c => .dec p c
def bKA : KemA Z.kem.toKem → KemA K.toKem | .ek e => .ek e | .ct c k => .ct c k | .key k => .key k
def tOQ : OQ K → OQ Z.kem | .ek p => .ek p | .enc p => .enc p | .dec p c => .dec p c | .test c k => .test c k | .corruption p l => .corruption p l
def bM (e : Made Z.kem) : Made K := ⟨e.p, e.ct, e.m, e.k⟩
def fM (e : Made K) : Made Z.kem := ⟨e.p, e.ct, e.m, e.k⟩
def bOA : OA Z.kem → OA K
  | .ek e => .ek e | .ct e c o => .ct e c (o.map (bM Z)) | .key k => .key k | .ok => .ok | .won => .won | .opened e d l => .opened e d (l.map (bM Z))
def tSl : Slot K → Slot Z.kem
  | .plain c => .plain (tC Z c) | .row n c => .row (tN Z n) (tK Z c) | .junk n c => .junk (tN Z n) (tK Z c) | .hedge p => .hedge p | .ik m => .ik m
  | .irow n c => .irow (tN Z n) (tK Z c)
def tNS (s : NSt K) : NSt Z.kem :=
  { τ := s.τ, names := s.names.map (tN Z), encs := tT (fun x => ((tN Z x.1.1, x.1.2), x.2)) (fun y => (y.1, tN Z y.2)) s.encs, made := s.made
    decd := s.decd, opn := tT id (fM Z) s.opn, cn := tT (tG Z) id s.cn, rows := s.rows.map (tG Z), lab := tT (tN Z) id s.lab, ks := s.ks
    apart := s.apart.map (tC Z), corrupted := s.corrupted, memo := tT (tN Z) (tN Z) s.memo }
/-- Draws and tests go together whatever they name. -/
def rqN : SQ (Slot K) ⊕ OQ K → SQ (Slot Z.kem) ⊕ OQ Z.kem → Prop
  | .inl (.show j), .inl (.show j') => j' = tSl Z j | .inl (.draw ..), .inl (.draw ..) => True | .inl (.probe ..), .inl (.probe ..) => True
  | .inr q, .inr q' => q' = tOQ Z q | _, _ => False
abbrev SimK {α α' : Type} (R : α → α' → Prop) : KP K α → KP Z.kem α' → Prop := Sim (fun q q' => q' = tKQ Z q) (bKA Z) R
abbrev SimN {α α' : Type} (R : α → α' → Prop) : NP K α → NP Z.kem α' → Prop := Sim (rqN Z) (Sum.map id (bOA Z)) R

section
variable (enc : K.EK → AK.Ky → K.CT × AK.Ky) (cd : Codec)
noncomputable def boxE (s : ISt K) : BQ K → KP K (BA K × ISt K)
  | .encTo sv tk i j e => match look s.encs ((s.name sv, tk), i, j, .inr e) with
      | some c => s.again c
      | none => .coin (unifT AK.Ky) fun m => ISt.again { s with
          encs := (((s.name sv, tk), i, j, .inr e), ((enc e m).1, .val (bytesOf (enc e m).2))) :: s.encs } ((enc e m).1, .val (bytesOf (enc e m).2))
  | q => boxI cd false s q
noncomputable def fairE (s : List (BQ K × BA K) × ISt K) (q : BQ K) : KP K (BA K × (List (BQ K × BA K) × ISt K)) :=
  if Fair cd s.1 q then (boxE enc cd s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else Prog.fail
noncomputable def boxNE (s : NSt K) : BQA K → NP K (BAA K × NSt K)
  | .q (.encTo sv tk i j e) => sask (.show (.row (s.name sv) (.coins tk i j e))) fun z =>
      .ret (.a (.ct (enc e (coinsOf z)).1 s.names.length), NSt.push { s with decd := (enc e (coinsOf z)).1 :: s.decd } (.val (bytesOf (enc e (coinsOf z)).2)))
  | q => boxN cd s q
noncomputable def runE (b : Bool) : AP K Bool → NSt K → NP K Bool
  | .ret x, _ => .ret x
  | .coin d k, s => .coin d fun y => runE b (k y) s
  | .ask q k, s => (boxNE enc cd s q).bind fun r => match r.1 with | .halt => .ret b | a => runE b (k a) r.2
end

theorem tNs_eq : ∀ l, tNs Z l = l.map (tN Z) | [] => rfl | _ :: l => congrArg _ (tNs_eq l)
theorem tN_vk (th i w ids l) : tN Z (.vk th i w ids l) = .vk th i w ids (l.map (tN Z)) := by rw [tN, tNs_eq]
def bK : KCall Z.kem → KCall K
  | .pair i j cx lo hi => .pair i j cx lo hi | .run a b c => .run a b c | .echo a b c d e => .echo a b c d e
  | .late a b c d => .late a b c d | .strm a b c d => .strm a b c d | .rkHash a b c => .rkHash a b c | .seedHash a b c => .seedHash a b c
  | .dither a b c d => .dither a b c d | .wide => .wide | .vtag a b c d => .vtag a b c d | .stream a b c => .stream a b c
  | .thash a b c => .thash a b c | .rcpt a b => .rcpt a b | .draw a b c d => .draw a b c d | .nonce a b => .nonce a b | .sv a b => .sv a b
  | .coins a b c d => .coins a b c d | .seed a b c => .seed a b c
mutual
def bN : KN Z.kem → KN K
  | .val v => .val v | .base n => .base n | .hedge p => .hedge p | .der k c => .der (bN k) (bK Z c)
  | .pair a b i j cx lo hi => .pair (bN a) (bN b) i j cx lo hi | .vk th i w ids l => .vk th i w ids (bNs l)
def bNs : List (KN Z.kem) → List (KN K) | [] => [] | n :: l => bN n :: bNs l
end
theorem bK_tK (c) : bK Z (tK Z c) = c := by cases c <;> rfl
mutual
theorem bN_tN : ∀ n, bN Z (tN Z n) = n
  | .val _ => rfl | .base _ => rfl | .hedge _ => rfl
  | .der k c => by rw [tN, bN, bN_tN k, bK_tK]
  | .pair a b .. => by rw [tN, bN, bN_tN a, bN_tN b]
  | .vk _ _ _ _ l => by rw [tN, bN, bNs_tNs l]
theorem bNs_tNs : ∀ l, bNs Z (tNs Z l) = l
  | [] => rfl
  | n :: l => by rw [tNs, bNs, bN_tN n, bNs_tNs l]
end
theorem inj_K (x y) (h : tK Z x = tK Z y) : x = y := by rw [← bK_tK Z x, h, bK_tK]
theorem inj_N (x y) (h : tN Z x = tN Z y) : x = y := by rw [← bN_tN Z x, h, bN_tN]
theorem inj_G (x y) (h : tG Z x = tG Z y) : x = y := Prod.ext (inj_N Z _ _ (congrArg Prod.fst h)) (inj_K Z _ _ (congrArg Prod.snd h))
theorem inj_C (x y) (h : tC Z x = tC Z y) : x = y := by
  cases x <;> cases y <;> simp only [tC, Call.pub.injEq, Call.key.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact ⟨h.1, inj_K Z _ _ h.2⟩
theorem inj_E {γ δ : Type} (x y : (KN K × γ) × δ) (h : ((tN Z x.1.1, x.1.2), x.2) = ((tN Z y.1.1, y.1.2), y.2)) : x = y :=
  Prod.ext (Prod.ext (inj_N Z _ _ (congrArg (·.1.1) h)) (congrArg (·.1.2) h)) (congrArg (·.2) h)
theorem tN_inj {x y} : tN Z x = tN Z y ↔ x = y := ⟨inj_N Z x y, congrArg _⟩
theorem tK_inj {x y} : tK Z x = tK Z y ↔ x = y := ⟨inj_K Z x y, congrArg _⟩
theorem bA_fA (a) : bA Z (fA Z a) = a := by cases a <;> rfl
theorem bAA_fAA (a) : bAA Z (fAA Z a) = a := by cases a <;> first | exact congrArg _ (bA_fA ..) | rfl
theorem kind_tK (c) : (tK Z c).kind = c.kind := by cases c <;> rfl
theorem makes_tK (c) : (tK Z c).makes = c.makes := by cases c <;> rfl
theorem len_tK (c) : (tK Z c).len = c.len := by cases c <;> rfl
theorem sim_tp {α : Type} (T : BP K α) : Sim (fun q q' => q' = tQ Z q) (bA Z) Eq T (tp Z T) := by
  induction T with
  | ret x => exact .ret rfl
  | ask q k ih => exact .ask rfl fun a => ih _
  | coin d k ih => exact .same ih
end E2E.AO
