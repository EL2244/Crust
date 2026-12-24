ENTRY(_start)
SECTIONS {
 . = 0x08000000;
 .text : { _se = .; *(.text*) *(.rodata*) . = ALIGN(64); etx = .; *(.bidv) KEEP(*(.dig)) . = ALIGN(4); image_digest = .; . += 32; }
 . = 0x20000000;
 .data : { _ram = .; *(.tx) *(.data*) }
 .bss : { *(.bss*) *(COMMON) . = ALIGN(4); _bss_end = .; }
 .board (NOLOAD) : { *(.board) }
 _slo = 0x20040000 - (RAM_BYTES - (_bss_end - _ram));
 /DISCARD/ : { *(.ARM.exidx*) }
}
