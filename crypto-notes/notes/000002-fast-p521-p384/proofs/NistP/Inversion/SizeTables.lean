import NistP.Inversion.SizeSound
import NistP.Inversion.CountThree
import NistP.Inversion.CountFifty

/-!
# Sizes of the long numbers by pass

The short number shrinks from the first step on, by 0.43 bits a step under the half-delta rule and by 0.38 under the
rule of period three.  The long number keeps its size for as many steps as there are bits and then shrinks
by 0.77 or 0.61 bits a step (`CountSize.lean`, `CountSizeThree.lean`).  The tables give the least powers of two
that the certificates allow at the end of each pass (at least 2 for the long number); `tools-divstep/sizes.py tables`
prints them.
-/
namespace NistP.Inversion

/-- STATUS: half-delta rule, inputs of `b` bits: after `n` steps with `129 b + 18 ≤ 56 n + 129 k`, the number that
the counter calls short (`g` if it is not negative, else `f`) is below `2^k`. -/
theorem halfDelta_short {b n k : Nat} (h : 129 * b + 18 ≤ 56 * n + 129 * k) {f g : Int} (hi : Input b f g) :
    |(run halfDelta (start f g) n).short| < 2 ^ k :=
  Cert.narrowLinear_sound Half.valid Half.describes Half.start_ok (u := 11010) (d := 10000)
    (by decide +kernel) h hi

/-- STATUS: rule of period three: the same after `n` steps with `188 b + 28 ≤ 71 n + 188 k`. -/
theorem periodThree_short {b n k : Nat} (h : 188 * b + 28 ≤ 71 * n + 188 * k) {f g : Int} (hi : Input b f g) :
    |(run periodThree (start f g) n).short| < 2 ^ k :=
  Cert.narrowLinear_sound Three.valid Three.describes Three.start_ok (u := 11080) (d := 10000)
    (by decide +kernel) h hi

def half50x384 : Sizes where
  bits := 384
  N := 50
  long :=
    [384, 384, 384, 384, 384, 384, 384, 372, 334, 296, 257, 219, 181, 142, 104, 66, 27, 1]
  short :=
    [363, 341, 320, 298, 276, 254, 233, 211, 189, 168, 146, 124, 102, 81, 59, 37, 16, 0]
  co :=
    [29, 57, 86, 114, 142, 170, 199, 227, 255, 284, 312, 340, 369, 397, 425, 453, 482, 510]

def half52x384 : Sizes where
  bits := 384
  N := 52
  long :=
    [384, 384, 384, 384, 384, 384, 384, 360, 320, 280, 241, 201, 161, 121, 81, 41, 1]
  short :=
    [362, 339, 317, 294, 272, 249, 227, 204, 181, 159, 136, 114, 91, 69, 46, 23, 1]
  co :=
    [30, 60, 89, 118, 148, 177, 207, 236, 266, 295, 324, 354, 383, 413, 442, 472, 501]

def half60x384 : Sizes where
  bits := 384
  N := 60
  long :=
    [384, 384, 384, 384, 384, 384, 357, 311, 265, 219, 173, 127, 81, 35, 1]
  short :=
    [359, 333, 306, 280, 254, 228, 202, 176, 150, 124, 98, 72, 46, 20, 0]
  co :=
    [35, 69, 103, 137, 170, 204, 238, 272, 306, 340, 374, 408, 442, 476, 510]

def three51x384 : Sizes where
  bits := 384
  N := 51
  long :=
    [384, 384, 384, 384, 384, 384, 384, 370, 339, 308, 277, 246, 215, 184, 154, 122, 91, 61, 29, 1]
  short :=
    [365, 346, 327, 308, 288, 269, 250, 231, 211, 192, 173, 154, 134, 115, 96, 76, 57, 38, 19, 0]
  co :=
    [32, 64, 96, 128, 159, 191, 223, 255, 286, 318, 350, 382, 413, 445, 477, 509, 540, 572, 604, 636]

def three60x384 : Sizes where
  bits := 384
  N := 60
  long :=
    [384, 384, 384, 384, 384, 384, 363, 326, 290, 254, 217, 181, 144, 108, 71, 35, 1]
  short :=
    [362, 339, 317, 294, 271, 249, 226, 203, 181, 158, 135, 113, 90, 67, 45, 22, 0]
  co :=
    [38, 75, 113, 150, 187, 225, 262, 299, 337, 374, 411, 449, 486, 523, 561, 598, 636]

def fifty50x384 : Sizes where
  bits := 384
  N := 50
  long :=
    [384, 384, 384, 384, 384, 384, 384, 375, 345, 315, 285, 255, 225, 195, 166, 136, 106, 75, 46, 16, 1]
  short :=
    [366, 347, 328, 310, 291, 272, 254, 235, 216, 197, 179, 160, 141, 122, 104, 85, 66, 48, 29, 10, 0]
  co :=
    [32, 64, 95, 126, 157, 189, 220, 251, 282, 314, 345, 376, 408, 439, 470, 501, 533, 564, 595, 626, 658]

def half50x521 : Sizes where
  bits := 521
  N := 50
  long :=
    [521, 521, 521, 521, 521, 521, 521, 521, 521, 521, 499, 461, 423, 384, 346, 308, 269, 231, 193, 154, 116,
     78, 39, 1]
  short :=
    [500, 478, 457, 435, 413, 391, 370, 348, 326, 305, 283, 261, 239, 218, 196, 174, 153, 131, 109, 88, 66,
     44, 22, 1]
  co :=
    [29, 57, 86, 114, 142, 170, 199, 227, 255, 284, 312, 340, 369, 397, 425, 453, 482, 510, 538, 567, 595,
     623, 652, 680]

def half52x521 : Sizes where
  bits := 521
  N := 52
  long :=
    [521, 521, 521, 521, 521, 521, 521, 521, 521, 521, 483, 443, 403, 363, 323, 283, 243, 203, 163, 124, 84,
     44, 4, 1]
  short :=
    [499, 476, 454, 431, 409, 386, 364, 341, 318, 296, 273, 251, 228, 206, 183, 160, 138, 115, 93, 70, 48,
     25, 2, 0]
  co :=
    [30, 60, 89, 118, 148, 177, 207, 236, 266, 295, 324, 354, 383, 413, 442, 472, 501, 530, 560, 589, 619,
     648, 678, 707]

def half60x521 : Sizes where
  bits := 521
  N := 60
  long :=
    [521, 521, 521, 521, 521, 521, 521, 521, 507, 461, 415, 369, 323, 277, 231, 185, 139, 93, 47, 1]
  short :=
    [496, 470, 443, 417, 391, 365, 339, 313, 287, 261, 235, 209, 183, 157, 131, 105, 79, 53, 27, 1]
  co :=
    [35, 69, 103, 137, 170, 204, 238, 272, 306, 340, 374, 408, 442, 476, 510, 544, 578, 612, 646, 680]

def three51x521 : Sizes where
  bits := 521
  N := 51
  long :=
    [521, 521, 521, 521, 521, 521, 521, 521, 521, 521, 497, 466, 436, 404, 374, 343, 311, 281, 250, 219, 188,
     157, 126, 95, 64, 33, 2]
  short :=
    [502, 483, 464, 445, 425, 406, 387, 368, 348, 329, 310, 291, 271, 252, 233, 213, 194, 175, 156, 136, 117,
     98, 79, 59, 40, 21, 2]
  co :=
    [32, 64, 96, 128, 159, 191, 223, 255, 286, 318, 350, 382, 413, 445, 477, 509, 540, 572, 604, 636, 667,
     699, 731, 762, 794, 826, 858]

def three60x521 : Sizes where
  bits := 521
  N := 60
  long :=
    [521, 521, 521, 521, 521, 521, 521, 521, 510, 474, 437, 401, 364, 328, 292, 255, 219, 182, 146, 110, 73,
     37, 1]
  short :=
    [499, 476, 454, 431, 408, 386, 363, 340, 318, 295, 272, 250, 227, 204, 182, 159, 136, 114, 91, 68, 46,
     23, 0]
  co :=
    [38, 75, 113, 150, 187, 225, 262, 299, 337, 374, 411, 449, 486, 523, 561, 598, 636, 673, 710, 748, 785,
     822, 860]

def fifty50x521 : Sizes where
  bits := 521
  N := 50
  long :=
    [521, 521, 521, 521, 521, 521, 521, 521, 521, 521, 504, 474, 445, 415, 384, 355, 325, 295, 265, 235, 205,
     175, 145, 115, 85, 55, 25, 1]
  short :=
    [503, 484, 465, 447, 428, 409, 391, 372, 353, 334, 316, 297, 278, 259, 241, 222, 203, 185, 166, 147, 128,
     110, 91, 72, 53, 35, 16, 0]
  co :=
    [32, 64, 95, 126, 157, 189, 220, 251, 282, 314, 345, 376, 408, 439, 470, 501, 533, 564, 595, 626, 658,
     689, 720, 752, 783, 814, 845, 877]

/-- STATUS: the table of sizes for 18 passes of 50 half-delta steps on 384 bits is true. -/
theorem half50x384_holds : half50x384.Holds halfDelta :=
  Cert.sizes_sound Half.valid Half.describes Half.start_ok (d := 94) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 17 passes of 52 half-delta steps on 384 bits is true. -/
theorem half52x384_holds : half52x384.Holds halfDelta :=
  Cert.sizes_sound Half.valid Half.describes Half.start_ok (d := 94) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 15 passes of 60 half-delta steps on 384 bits is true. -/
theorem half60x384_holds : half60x384.Holds halfDelta :=
  Cert.sizes_sound Half.valid Half.describes Half.start_ok (d := 94) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 20 passes of 51 steps of the rule of period three on 384 bits is true. -/
theorem three51x384_holds : three51x384.Holds periodThree :=
  Cert.sizes_sound Three.valid Three.describes Three.start_ok (d := 95) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 17 passes of 60 steps of the rule of period three on 384 bits is true. -/
theorem three60x384_holds : three60x384.Holds periodThree :=
  Cert.sizes_sound Three.valid Three.describes Three.start_ok (d := 95) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 21 passes of 50 steps of the rule of period 50 on 384 bits is true. -/
theorem fifty50x384_holds : fifty50x384.Holds periodFifty :=
  Cert.sizes_sound Fifty.valid Fifty.describes Fifty.start_ok (d := 79) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 24 passes of 50 half-delta steps on 521 bits is true. -/
theorem half50x521_holds : half50x521.Holds halfDelta :=
  Cert.sizes_sound Half.valid Half.describes Half.start_ok (d := 94) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 24 passes of 52 half-delta steps on 521 bits is true. -/
theorem half52x521_holds : half52x521.Holds halfDelta :=
  Cert.sizes_sound Half.valid Half.describes Half.start_ok (d := 94) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 20 passes of 60 half-delta steps on 521 bits is true. -/
theorem half60x521_holds : half60x521.Holds halfDelta :=
  Cert.sizes_sound Half.valid Half.describes Half.start_ok (d := 94) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 27 passes of 51 steps of the rule of period three on 521 bits is true. -/
theorem three51x521_holds : three51x521.Holds periodThree :=
  Cert.sizes_sound Three.valid Three.describes Three.start_ok (d := 95) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 23 passes of 60 steps of the rule of period three on 521 bits is true. -/
theorem three60x521_holds : three60x521.Holds periodThree :=
  Cert.sizes_sound Three.valid Three.describes Three.start_ok (d := 95) (e := 100) (by decide +kernel)

/-- STATUS: the table of sizes for 28 passes of 50 steps of the rule of period 50 on 521 bits is true. -/
theorem fifty50x521_holds : fifty50x521.Holds periodFifty :=
  Cert.sizes_sound Fifty.valid Fifty.describes Fifty.start_ok (d := 79) (e := 100) (by decide +kernel)

end NistP.Inversion
